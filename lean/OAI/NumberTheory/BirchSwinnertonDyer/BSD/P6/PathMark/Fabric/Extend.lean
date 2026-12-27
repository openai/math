module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.All.Covers

/-!
# Extending sections by a power

First assuming one list generates on the region of interest.
Then generally for coherent objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ} {F G : Fabric X} {x : X.space.All} {c : X.space.AffChart}

theorem qc (U : Set X.space.All) : IsCompact U :=
  have : TopologicalSpace.NoetherianSpace X.space.All := All.inducing_support.noetherianSpace
  TopologicalSpace.NoetherianSpace.isCompact U

private theorem cleared {ι : Type} [Fintype ι] {s : ι → F.Raw}
    (hs : ∀ x ∈ c.region, F.GeneratesAt s x)
    {a : c.S} (hx : x ∈ c.region) {v : F.Raw} (hv : F.On (c.away a).region v) :
    ∀ᶠ n : ℕ in atTop, F.Valid (c.value (a^n) • v) x := by
  obtain ⟨b,e⟩ := expansion (fun y hy ↦ hs y (AffChart.region_mono (c.away_le _) hy)) hv
  let d : All.FieldSections X.space F.fiber := {
    inner := Set.univ
    valid := fun y w ↦ F.Valid w y
    eventually := F.event
    congr := fun h r ↦ F.cong h (r.mono fun _ k ↦ k trivial)
    zero := F.zero
    add := F.add
    smul := fun h k ↦ F.smul k h
  }
  exact d.scale_local hx v ⟨_,_,b,s,(hs x hx).valid,fun y hy _ ↦ (e y hy).symm⟩

private theorem local_clear (h : F.Co) {r} (hr : AlgAt r x) {v}
    (hv : ∀ᶠ y in 𝓝 x, r y ≠ 0 → F.Valid v y) :
    ∀ᶠ n : ℕ in atTop, F.Valid ((r^n) • v) x := by
  obtain ⟨_,_,s,hs⟩ := h x
  obtain ⟨c,hx,hc⟩ := AffChart.exists_region (hs.and (hr.eventually.and hv))
  obtain ⟨a,e⟩ := c.exists_value r (fun y hy ↦ (hc y hy).2.1)
  have hon : F.On (c.away a).region v := by
    intro y hy
    have k := AffChart.region_mono (c.away_le _) hy
    apply (hc y k).2.2
    rw [e k]
    exact (c.mem_region_away _ _).mp hy
  filter_upwards [cleared (fun y hy ↦ (hc y hy).1) hx hon] with n hn
  apply F.cong hn
  filter_upwards [c.region_mem hx] with y hy
  rw [Pi.smul_apply',Pi.smul_apply', c.value_pow hy,Pi.pow_apply,e hy]

/-- Twisted extension on any open. -/
theorem Co.extend_twist (h : F.Co) {U : Set X.space.All} (o : IsOpen U)
    {d : Scale X} {r} (hr : ∀ x ∈ U, d.Reg r x)
    {v} (hv : ∀ x ∈ U, r x ≠ 0 → F.Valid v x) :
    ∀ᶠ n : ℕ in atTop, (F.twist (d^n)).On U ((r^n) • v) := by
  let V (n : ℕ) := U ∩ {x | (F.twist (d^n)).Valid ((r^n) • v) x}
  have op n : IsOpen (V n) :=
    o.inter (isOpen_iff_mem_nhds.mpr fun _ k ↦ (F.twist _).event k)
  have m : Monotone V := by
    apply monotone_nat_of_le_succ
    rintro n x ⟨hx,k⟩
    refine ⟨hx,?_⟩
    change (F.twist _).Valid _ _
    rw [pow_succ,pow_succ',mul_smul]
    exact F.scale_shift (hr x hx) k
  have cov : U ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨n,k⟩ := (local_clear h (hr x hx) (v := v)
      (by filter_upwards [o.mem_nhds hx] with y hy using
            fun e ↦ hv y hy (right_ne_zero_of_mul e))).exists
    refine Set.mem_iUnion.mpr ⟨n,hx,?_⟩
    change (F.twist _).Valid _ _
    rw [valid_twist,Scale.frm_pow,←inv_pow,Units.smul_def, Units.val_pow_eq_pow_val,
      ←mul_smul,←mul_pow]
    exact k
  obtain ⟨n,k⟩ := (qc U).elim_directed_cover V op cov m.directed_le
  filter_upwards [eventually_ge_atTop n] with i hi using fun _ hx ↦ (m hi (k hx)).2

theorem Co.extend (h : F.Co) {U : Set X.space.All} (o : IsOpen U)
    {r} (hr : ∀ x ∈ U, AlgAt r x)
    {v} (hv : ∀ x ∈ U, r x ≠ 0 → F.Valid v x) :
    ∀ᶠ n : ℕ in atTop, F.On U ((r^n) • v) := by
  simpa [On, valid_twist] using
    h.extend_twist o (fun x hx ↦ Scale.Reg.one_iff.mpr (hr x hx)) hv

/-- Extension on principal opens. -/
def Quasi (F : Fabric X) : Prop :=
  ∀ (c : X.space.AffChart) (a : c.S) (v : F.Raw),
    F.On (c.away a).region v →
    ∀ᶠ n : ℕ in atTop, F.On c.region (c.value (a^n) • v)

theorem Co.quasi (h : F.Co) : F.Quasi := by
  intro c a v hv
  filter_upwards [h.extend c.isOpen_region (fun _ k ↦ c.algAt k a)
    (fun _ _ e ↦ hv ((c.mem_region_away _ _).mpr e))] with n k
  intro x hx
  refine F.cong (k hx) ((c.region_mem hx).mono fun y hy ↦ ?_)
  rw [Pi.smul_apply',Pi.smul_apply',Pi.pow_apply,c.value_pow hy]

theorem Quasi.ker (h : F.Quasi) (f : F ⟶ G) : (ker f).Quasi := by
  intro c a v hv
  filter_upwards [h c a v (fun _ hx ↦ (hv hx).1),eventually_gt_atTop 0] with n k hn
  intro x hx
  refine ⟨k hx,(c.region_mem hx).mono fun y hy ↦ ?_⟩
  rw [map_smul,Pi.smul_apply',c.value_pow hy]
  by_cases e : c.value a y = 0
  · rw [e,zero_pow hn.ne',zero_smul]
  · rw [(hv ((c.mem_region_away _ _).mpr e)).2.self_of_nhds, smul_zero]

theorem Quasi.absorb (h : F.Quasi) (hx : x ∈ c.region) {v} (hv : F.Valid v x) :
    Absorb (⊤ : Submodule c.S (F.Sect c)) x v := by
  obtain ⟨a,k,ha⟩ := c.exists_away_region hx (F.event hv)
  obtain ⟨n,r⟩ := (h c a v (fun _ ↦ ha _)).exists
  refine ⟨a^n, ?_, ⟨_,fun h ↦ r h,fun h ↦ ?_⟩,trivial,rfl⟩
  · rw [c.value_pow hx]; exact pow_ne_zero _ ((c.mem_region_away _ _).mp k)
  · rw [Pi.smul_apply',c.value_out h,zero_smul]

theorem Quasi.generates (h : F.Quasi) {ι : Type} [Fintype ι] {s : ι → F.Sect c}
    (hs : Submodule.span c.S (Set.range s) = ⊤) (hx : x ∈ c.region) :
    F.GeneratesAt (fun i ↦ (s i).val) x := by
  apply generates_of_absorb hx
  rw [hs]
  exact fun _ ↦ h.absorb hx

theorem Quasi.co (h : F.Quasi)
    (k : ∀ x, ∃ c : X.space.AffChart, x ∈ c.region ∧ Module.Finite c.S (F.Sect c)) :
    F.Co := by
  intro x
  obtain ⟨c,hx,_⟩ := k x
  obtain ⟨_,s,hs⟩ := Module.Finite.exists_fin (R := c.S) (M := F.Sect c)
  exact ⟨_,_,_,(c.region_mem hx).mono fun _ ↦ h.generates hs⟩

theorem Co.finite (h : F.Co) (c : X.space.AffChart) : Module.Finite c.S (F.Sect c) := by
  suffices ∃ M : Submodule c.S (F.Sect c), M.FG ∧
      ∀ x ∈ c.region, ∀ v, F.Valid v x → Absorb M x v by
    obtain ⟨M,m,r⟩ := this
    rw [Absorb.top r] at m
    exact ⟨m⟩
  refine c.isCompact_region.induction_on
    ⟨⊥, Submodule.fg_bot, fun _ ↦ False.elim⟩ ?_ ?_ ?_
  · rintro _ _ e ⟨M,m,r⟩
    exact ⟨M,m,fun _ hx ↦ r _ (e hx)⟩
  · rintro _ _ ⟨M,m,r⟩ ⟨N,n,t⟩
    exact ⟨_,m.sup n,fun x hx v hv ↦ hx.elim (fun k ↦ (r x k v hv).mono le_sup_left)
      (fun k ↦ (t x k v hv).mono le_sup_right)⟩
  · intro x hx
    obtain ⟨_,_,s,hs⟩ := h x
    choose a ha t _ e using show ∀ i, Absorb (⊤ : Submodule c.S (F.Sect c)) x (s i)
      from fun i ↦ h.quasi.absorb hx (hs.self_of_nhds.valid i)
    let M := Submodule.span c.S (Set.range t)
    have k (i) : Absorb M x (s i) :=
      ⟨_,ha i,_,Submodule.subset_span (Set.mem_range_self i),e i⟩
    exact ⟨_,mem_nhdsWithin_of_mem_nhds
      ((c.region_mem hx).and (hs.and (eventually_all.mpr fun i ↦ (k i).event))),
      M,Submodule.fg_span (Set.finite_range _),
      fun _ ⟨hy,hy',hy''⟩ _ ↦ Absorb.of_generates hy' hy hy''⟩

variable {f : F ⟶ G}

/-- Lift a section if locally liftable. -/
theorem Quasi.lift (h : F.Quasi) (f : F ⟶ G) (w : G.Sect c)
    (k : ∀ x ∈ c.region, ∃ v, F.Valid v x ∧ ∀ᶠ y in 𝓝 x, f.act v y = w.val y) :
    w ∈ LinearMap.range (f.sect c) := by
  refine Absorb.mem fun x hx ↦ ?_
  obtain ⟨v,hv,e⟩ := k x hx
  simpa [Submodule.map_top] using ((h.absorb hx hv).map f).cong e

theorem Thin.sect (h : Thin f) (c : X.space.AffChart) :
    Function.Injective (f.sect c) :=
  fun s t e ↦ Sect.ext fun _ hx ↦
    (h.ext f (s.valid hx) (t.valid hx) (.of_forall fun y ↦
      congrArg (fun z ↦ z.val y) e)).self_of_nhds

theorem Thick.sect (h : Thick f) (k : F.Quasi) (c : X.space.AffChart) :
    Function.Surjective (f.sect c) :=
  fun w ↦ k.lift f w (fun _ hx ↦ h (w.valid hx))

theorem Co.ker (h : F.Co) (f : F ⟶ G) : (ker f).Co := by
  refine (h.quasi.ker f).co fun x ↦ ?_
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  have := noeth X c
  have := h.finite c
  exact ⟨c,hx,Module.Finite.of_injective _ ((thin_inc f).sect c)⟩

theorem Clean.sect (h : Clean f) (c : X.space.AffChart) :
    Function.Bijective (f.sect c) := by
  refine ⟨h.1.sect c,fun w ↦ ?_⟩
  obtain ⟨v,k⟩ := h.lift w.val
  have hv : F.On c.region v := fun x hx ↦ (k x (w.valid hx)).1
  refine ⟨cut c hv, Sect.ext fun x hx ↦ ?_⟩
  rw [val_sect, f.act_congr (cut_val _ hx)]
  exact (k x (w.valid hx)).2

variable {H : Fabric X} {g : G ⟶ H}

theorem Short.exact_sect (s : Short f g) (c : X.space.AffChart) :
    Function.Exact (f.sect c) (g.sect c) := by
  intro w
  constructor
  · intro e
    let w' : (ker g).Sect c :=
      ⟨w.val,fun hx ↦ ⟨w.valid hx,.of_forall fun y ↦ congrArg (fun z ↦ z.val y) e⟩,w.out⟩
    obtain ⟨v,r⟩ := (s.clean_intoKer.sect c).2 w'
    exact ⟨v, Sect.val_injective (congrArg (Sect.val (F := ker g)) r)⟩
  · rintro ⟨v,rfl⟩
    exact Sect.ext fun _ hx ↦ s.cancel (v.valid hx)

structure SES {A B C : Type} [Zero C] (f : A → B) (g : B → C) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective g
  exact : Function.Exact f g

theorem Short.sect (s : Short f g) (k : G.Quasi) (c : X.space.AffChart) :
    SES (f.sect c) (g.sect c) :=
  ⟨s.thin.sect c,s.thick.sect k c,s.exact_sect c⟩

theorem Quasi.repr (h : F.Quasi) (hx : x ∈ c.region) {v} (hv : F.Valid v x) :
    ∃ (s : F.Sect c) (a : X.space.All → ℂ), AlgAt a x ∧
      ∀ᶠ y in 𝓝 x, a y • s.val y = v y :=
  have ⟨_,_,k⟩ := (h.absorb hx hv).repr
  ⟨_,k⟩

theorem Quasi.repr_zero (h : F.Quasi) (hx : x ∈ c.region) {v} (hv : F.Valid v x)
    (he : ∀ᶠ y in 𝓝 x, f.act v y = 0) :
    ∃ (s : F.Sect c) (a : X.space.All → ℂ), f.sect c s = 0 ∧ AlgAt a x ∧
      ∀ᶠ y in 𝓝 x, a y • s.val y = v y :=
  have ⟨s,a,k⟩ := (h.ker f).repr hx (v := v) ⟨hv,he⟩
  ⟨(inc f).sect c s,a,Sect.ext (fun _ hx ↦ (s.valid hx).2.self_of_nhds),k⟩

theorem thin_of_sect (h : F.Quasi)
    (k : ∀ x, ∃ c : X.space.AffChart, x ∈ c.region ∧ Function.Injective (f.sect c)) :
    Thin f := by
  intro x v hv he
  obtain ⟨c,hx,i⟩ := k x
  obtain ⟨s,a,z,_,e⟩ := h.repr_zero hx hv he
  obtain rfl : s = 0 := i (z.trans (map_zero _).symm)
  filter_upwards [e] with y hy
  rw [←hy]; exact smul_zero _

theorem thick_of_sect (h : G.Quasi)
    (k : ∀ x, ∃ c : X.space.AffChart, x ∈ c.region ∧ Function.Surjective (f.sect c)) :
    Thick f := by
  intro x w hw
  obtain ⟨c,hx,i⟩ := k x
  obtain ⟨s,a,ha,e⟩ := h.repr hx hw
  obtain ⟨v,rfl⟩ := i s
  exact ⟨_,F.smul ha (v.valid hx), by rw [map_smul]; exact e⟩

theorem short_of_sect (p : F.Quasi) (q : G.Quasi) (r : H.Quasi)
    (k : ∀ x, ∃ c : X.space.AffChart, x ∈ c.region ∧ SES (f.sect c) (g.sect c)) :
    Short f g where
  thin := thin_of_sect p (fun x ↦ have ⟨c,e,h⟩ := k x; ⟨c,e,h.inj⟩)
  thick := thick_of_sect r (fun x ↦ have ⟨c,e,h⟩ := k x; ⟨c,e,h.surj⟩)
  cancel {x v} hv := by
    obtain ⟨c,hx,i⟩ := k x
    obtain ⟨s,a,_,e⟩ := p.repr hx hv
    have z : (f ≫ g).atPt x (s.val x) = 0 :=
      congrArg (fun t ↦ t.val x) ((i.exact _).mpr ⟨s,rfl⟩)
    rw [act_apply, ←e.self_of_nhds,map_smul,z,smul_zero]
  lift {x w} hw he := by
    obtain ⟨c,hx,i⟩ := k x
    obtain ⟨s,a,z,ha,e⟩ := q.repr_zero hx hw he
    obtain ⟨v,rfl⟩ := (i.exact _).mp z
    exact ⟨_,F.smul ha (v.valid hx), by rw [map_smul]; exact e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
