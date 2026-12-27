module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Pairing

/-!
# Pullback along circles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory


namespace Bar.Reader

open Sing Function
open Common TruncPath
open scoped TensorProduct

variable {B B' X : TopCat.{0}} {S : Reader B X} {S' : Reader B' X}
  {T : Reader X X} {x y : X} {K : Type} [Field K] {d : ℕ}

abbrev Disk := TopCat.of {z : ℂ // z ≠ 0}

private lemma disk_plane : PlaneLike Disk :=
  ⟨{0},Set.finite_singleton _,⟨.refl _⟩⟩

private lemma retract :
    ∃ (i : C(AddCircle (1 : ℝ), Disk)) (r : C(Disk,AddCircle (1 : ℝ))), LeftInverse r i := by
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 from one_ne_zero)
  let h := CircleMark.puncturedPlane.equiv
  refine ⟨h.toFun.comp ⟨e,e.continuous⟩,
    ⟨e.symm ∘ h.invFun, e.symm.continuous.comp h.invFun.continuous⟩, fun p => ?_⟩
  exact (congrArg e.symm (show h.invFun (h.toFun (e p)) = e p from Subtype.ext
    (show ‖(e p:ℂ)‖⁻¹ • (e p:ℂ) = _ by simp))).trans (e.symm_apply_apply _)

private lemma disk_probe (p : PathQ y y) :
    ∃ (b : Disk) (f : Disk ⟶ X) (hy : f b = y) (q : PathQ b b),
      (q.push f.hom.continuous).cast hy.symm hy.symm = p := by
  induction p using Path.Homotopic.Quotient.ind
  rename_i p
  obtain ⟨i,r,h⟩ := retract
  let g : C(AddCircle (1 : ℝ), X) := ⟨_, AddCircle.liftIco_zero_continuous
    (f := p.extend) (by simp) p.continuous_extend.continuousOn⟩
  have low (x : ℝ) (hx : x ∈ Set.Ico 0 1) : g x = p.extend x :=
    AddCircle.liftIco_zero_coe_apply (f := p.extend) hx
  have zero : g 0 = y := by simpa using low 0 ⟨le_rfl,zero_lt_one⟩
  let q : Path (i 0) (i 0) := ⟨⟨fun t => i t.val, i.continuous.comp
    ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)⟩, by simp, congrArg i (AddCircle.coe_period _)⟩
  refine ⟨i 0, TopCat.ofHom (g.comp r), (congrArg g (h 0)).trans zero, .mk q, ?_⟩
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext ?_)
  funext t
  change g (r (i t.val)) = p t
  rw [h]
  rcases t.2.2.lt_or_eq with h|h
  · exact (low _ ⟨t.2.1,h⟩).trans (p.extend_apply t.2)
  rw [h,AddCircle.coe_period,zero]
  exact ((congrArg p (Subtype.ext h : t = 1)).trans p.target).symm

def Dark (y : X) (v : Betti X K) : Prop :=
  ∀ (b : Disk) (f : Disk ⟶ X), f b = y → bPull f.hom.continuous K v = 0

lemma dark_zero [PathConnectedSpace X] {y : X} {v : Betti X K}
    (hf : ∀ i, 1 < i → (Betti X K).part i v = 0) (h : Dark y v) : v = 0 := by
  refine DG.part_ext (fun i => ?_)
  rw [map_zero]
  by_cases hi : i < 0
  · exact Betti_GE _ _ hi ((Betti X K).deg_part i v)
  by_cases hi' : i > 1
  · exact hf i hi'
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · let b : Disk := ⟨1, one_ne_zero⟩
    have e : bAtPt y v = 0 :=
      (bAtPt_bPull b (TopCat.const y).hom.continuous v).symm.trans (by rw [h b _ rfl, map_zero])
    rw [bAtPt_const y v,e,map_zero]
  · refine evalLoop_ext y ((Betti X K).deg_part 1 v) (by simp) (fun p => ?_)
    obtain ⟨b,f,e,q,rfl⟩ := disk_probe p
    rw [map_zero, evalLoop_cast, ← evalLoop_bPull, DG.Hom.map_part, h b f e, map_zero,map_zero]

section
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def slash (m : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  TensorProduct.lift ((LinearMap.lsmul K V).comp m).flip

lemma slash_tmul (m : W →ₗ[K] K) (v : V) (w : W) :
    slash m (v ⊗ₜ[K] w) = m w • v := by rw [slash, TensorProduct.lift.tmul]; rfl

open Filter in
lemma slash_ext (z : V ⊗[K] W) (h : ∀ m, slash m z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis K W
  have repair (u : V ⊗[K] W) :
      ∀ᶠ s in atTop, (∑ i ∈ s, slash (b.coord i) u ⊗ₜ[K] b i) = u := by
    induction u with
    | add u v a c =>
      filter_upwards [a,c] with s a c
      simp [TensorProduct.add_tmul,Finset.sum_add_distrib,a,c]
    | tmul v w =>
      filter_upwards [eventually_ge_atTop (b.repr w).support] with s hs
      have e : ∑ i ∈ s, b.coord i w • b i = w :=
        (Finset.sum_subset hs (by
          intro i _ hi
          simp [Finsupp.notMem_support_iff.mp hi])).symm.trans (b.linearCombination_repr w)
      simp_rw [slash_tmul, TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum,e]
  rcases (repair z).exists with ⟨s,e⟩
  simpa [h] using e.symm
end

namespace Reach

variable (h : S.Reach T)

def glance (b : FiniteType B) (m : (T.W d).B K →ₗ[K] K) :
    (S.Z d).B K →+ Betti B K :=
  (slash m).toAddMonoidHom.comp
    (AddEquiv.ofBijective h.vfork.toAddMonoidHom (h.vfork_bijective b)).symm.toAddMonoidHom

lemma glance_vfork (b : FiniteType B) (m : (T.W d).B K →ₗ[K] K) (x) :
    h.glance b m (h.vfork x) = slash m x :=
  congrArg (slash m)
    ((AddEquiv.ofBijective h.vfork.toAddMonoidHom (h.vfork_bijective b)).symm_apply_apply x)

lemma glance_fork (b : FiniteType B) (m : (T.W d).B K →ₗ[K] K) (x y) :
    h.glance b m (h.fork x y) = m y • x := by
  rw [← vfork_tmul, glance_vfork]
  exact slash_tmul _ _ _

lemma glance_zero (b : FiniteType B) (z : (S.Z d).B K) (e : ∀ m, h.glance b m z = 0) :
    z = 0 := by
  obtain ⟨w,rfl⟩ := (h.vfork_bijective b).2 z
  simp_rw [glance_vfork] at e
  rw [slash_ext w e,map_zero]

include h in
lemma probe_glance [PathConnectedSpace B] [Nonempty X] (s : Begins K T d)
    (a : FiniteType B) (p : B)
    {z} (hz : ((S.Z d).B K).Deg 2 z) (hg : (S.g d).B K z = 0)
    (e : ∀ (b : Disk) (f : Disk ⟶ B), f b = p →
      ∃ (U : Reader Disk X), U.Reach T ∧ ∃ L : U.Link S,
        L.b = f ∧ L.x = 𝟙 _ ∧ (L.zz d).B K z = 0) :
    z = 0 := by
  apply h.glance_zero a
  intro m
  apply dark_zero (y := p)
  · intro i hi
    refine h.ker_induction s a hz hg
      (P := fun z => (Betti B K).part i (h.glance a m z) = 0) ?_ ?_ ?_
    · simp
    · intro _ _ hz hz'; simp [hz,hz']
    intro j k jk hj hk x y hx hy
    rw [glance_fork]
    exact (hx.smul _).eq_zero (by omega)
  intro b f bf
  obtain ⟨U,g,L,rfl,rfl',e⟩ := e b f bf
  let q := g.glance disk_plane.finiteType m
  suffices bPull L.b.hom.continuous K (h.glance a m z) = q ((L.zz d).B K z) by
    rw [this,e,map_zero]
  refine h.ker_induction s a hz hg
    (P := fun z => bPull L.b.hom.continuous K (h.glance a m z) = q ((L.zz d).B K z)) ?_ ?_ ?_
  · simp
  · intro _ _ hz hz'; simp [hz,hz']
  intro _ _ _ _ _ x y _ _
  rw [glance_fork, g.link_fork _ L rfl']
  exact (bPull_linear _ _ _ _ _).trans (g.glance_fork ..).symm

end Reach

lemma Link.j_B (L : S.Link S') (z : (S'.W (d+1)).B K) :
    (L.zz d).B K ((S'.j d).B K z) = (S.j d).B K ((L.w (d+1)).B K z) := by
  rw [← postB, L.j_w]
  simp [Dia.Hom.B]

section

/-- Reader with endpoint ranging along a probe. -/
abbrev spin (x : X) (f : Disk ⟶ X) : Fan Disk X :=
  (wind x).pull f f.hom.continuous

lemma spinning (x : X) (f : Disk ⟶ X) : (spin x f).spread.Reach (last x) :=
  ⟨total_last _,rfl⟩

lemma probe_one [PathConnectedSpace X] (a : FiniteType X)
    (y : X) {u} (hu : (((last x).W d).B K).Deg 1 u)
    (e : ∀ (b : Disk) (f : Disk ⟶ X),
      f b = y → ((spinning x f).res.w d).B K u = 0) : u = 0 := by
  cases d with
  | zero =>
    have onto := ((last x).rootIso.ev_bijective (Sing K)).2
    obtain ⟨v,hv,rfl⟩ := ((last x).rootIso.hom.B K).lift_deg₀ hu (onto u)
    suffices v = 0 by rw [this,map_zero]
    apply dark_zero (y := y) (fun i hi => hv.eq_zero (by omega))
    intro b f bf
    apply (((spin x f).spread.rootIso.ev_bijective (Sing K)).1)
    rw [map_zero]
    have he := e b f bf
    rw [Link.w_zero] at he
    erw [← postB, Link.rt_rootIso, postB] at he
    exact he
  | succ d =>
    refine (total_last x).j_inj K (by decide) hu ?_
    refine (total_last x).reach.probe_glance ((total_last x).begins K a d) a y
      ((((last x).j d).B K).deg hu)
      ((((last x).les (Sing K) d).range_j _).mp ⟨u,rfl⟩).1 ?_
    intro b f bf
    exact ⟨_, spinning x f, (spinning x f).res, rfl,rfl, by rw [Link.j_B, e b f bf,map_zero]⟩

open TopologicalSpace

local instance : PathConnectedSpace Disk := disk_plane.pathConnectedSpace
local instance : MetrizableSpace Disk :=
  inferInstanceAs (MetrizableSpace {z : ℂ // z ≠ 0})

lemma probe_lift (b : Disk) (f : Disk ⟶ X)
    {u} (hu : (((stand x (f b)).W d).B K).Deg 0 u)
    (h : ∀ p, sail x d K (p : PathQ (f b) (f b)) u = u) :
    ∃ v, (((spin x f).spread.W d).B K).Deg 0 v ∧
      (((spin x f).includeFiber b).w d).B K v = u := by
  refine ((((spin x f).includeFiber b).w d).B K).lift_deg₀ hu ?_
  rw [incl_w]
  refine invariant_lift disk_plane.isBouquet ((spin x f).fan_threaded d) u ?_
  intro p
  have he := h (p.push f.hom.continuous)
  rw [sail, Dia.ThreadedT.motionQ_push] at he
  exact he

lemma inv_j_zero [PathConnectedSpace X] (a : FiniteType X)
    {u} (hu : (((stand x y).W (d+1)).B K).Deg 0 u)
    (h : ∀ p, sail x (d+1) K (p : PathQ y y) u = u) :
    ((stand x y).j d).B K u = 0 := by
  have bij : Bijective (((stands x y).reach.er d).B K) :=
    ((stands x y).reach.erIso d isDot.term).ev_bijective _
  obtain ⟨v,hv,e⟩ := (((stands x y).reach.er d).B K).lift_deg₀
    ((((stand x y).j d).B K).deg hu) (bij.2 _)
  suffices v = 0 by rw [← e,this,map_zero]
  refine probe_one a y hv ?_
  intro b f bf
  subst y
  let L : (stand x (f b)).Link (spin x f).spread := (spin x f).includeFiber b
  obtain ⟨w,hw,ew⟩ := probe_lift b f hu h
  obtain ⟨hg,hf⟩ := (((spin x f).spread.les (Sing K) d).range_j _).mp ⟨w,rfl⟩
  obtain ⟨v',-,ev⟩ := (spinning x f).erase_one ((total_last x).begins K a d)
    disk_plane.finiteType ((((spin x f).spread.j d).B K).deg hw) hg
  have e' : v = v' := by
    apply bij.1
    rw [e, ← (stands x (f b)).reach.link_er (spinning x f) d L rfl, postB, ev, Link.j_B]
    exact congrArg _ ew.symm
  rw [e', ← Reach.f_er, postB, ev]
  exact hf

lemma sail_scalar [PathConnectedSpace X] (a : FiniteType X)
    {u} (hu : (((stand x y).W d).B K).Deg 0 u)
    (h : ∀ p, sail x d K (p : PathQ y y) u = u) :
    ∃ c, (stand x y).seed d K c = u := by
  induction d with
  | zero =>
    have := (stands x y).rootDot.uniq
    simp_rw [seed_zero]
    exact bCnst_surjective _ _ u
  | succ d ih =>
    obtain ⟨v,hv,rfl⟩ := (((stand x y).i d).B K).lift_deg₀ hu
      ((((stand x y).les (Sing K) d).exact _).mp (inv_j_zero a hu h))
    obtain ⟨c,rfl⟩ := ih hv (by
      intro p
      refine sub_eq_zero.mp ((stands x y).i_zero a (((sail _ _ _ p).deg₀ hv).sub hv) ?_)
      rw [map_sub, ← sail_i,h,sub_self])
    exact ⟨c,(stand x y).seed_step d c⟩

end

variable [PathConnectedSpace X]

namespace Ends

lemma pair_zero_stands (a : FiniteType X)
    {v} (hv : (((stand x y).W d).B K).Deg 0 v)
    (e : (stands x y).pair d K v = 0) : v = 0 := by
  refine (sail_nil K x y d v).fixed_induction
    (C := fun w => (((stand x y).W d).B K).Deg 0 w ∧ (stands x y).pair d K w = 0)
    ?_ ?_ ⟨hv,e⟩
  · rintro w ⟨hw,ew⟩ p
    refine ⟨((sail _ _ _ p).deg₀ hw).sub hw, ?_⟩
    rw [map_sub, ew, sub_zero]
    change (stands x y).pair d K (sail x d K p w) = 0
    refine LinearMap.ext (fun z => ?_)
    obtain ⟨u,rfl⟩ := (append p).surjective z
    rw [pair_sail, ew]
    rfl
  · rintro w ⟨hw,ew⟩ hp
    obtain ⟨c,rfl⟩ := sail_scalar a hw hp
    have hc : c = 0 := by
      simpa [pair_seed] using LinearMap.congr_fun ew (cls K d (PathQ.some x y))
    rw [hc, map_zero]

/-- Path evaluations separate bar classes of degree zero. -/
theorem detected (s : S.Ends x y) (a : FiniteType X)
    {v} (hv : ((S.W d).B K).Deg 0 v) (e : s.pair d K v = 0) : v = 0 := by
  let L := s.ashore
  have inj : Injective ((L.w d).B K) :=
    ((L.wIso d (isDot.iso s.dot _) (show IsIso (𝟙 X) by infer_instance)).ev_bijective _).1
  apply inj
  rw [map_zero]
  refine pair_zero_stands a (((L.w d).B K).deg₀ hv) (LinearMap.ext (fun p => ?_))
  rw [pair_id _ s L rfl,e]

end Ends

end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
