module

public import OAI.NumberTheory.Langlands.AG.Dormant.Hearth
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Moon
public import OAI.NumberTheory.Langlands.AG.GD.ThinsAPI
import OAI.NumberTheory.Langlands.AG.Dormant.Mill.Cyclic
import OAI.NumberTheory.Langlands.AG.Dormant.Mill.Flight
import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Slice

namespace OAI.NumberTheory.Langlands.AG.Dormant.Mill

open Space _root_.CategoryTheory

set_option autoImplicit false

variable {k : Type} [Field k]

/-!
## Exact tools and uniqueness of band price for the scissors
-/

section Blade

section

variable [CladAPI k] {X : Room k} {A B K L M N : EQC X.gd}
  {i : K ⟶ M} {q : M ⟶ N}

private theorem kernel_iso {j : L ⟶ M} (a : Short i q) (b : Short j q) :
    Nonempty (K ≅ L) := by
  obtain ⟨p, e, h⟩ := emerge a.toLast b
  have : IsIso p := by
    refine isIso_flat p fun _ x f => ⟨?_, h x⟩
    intro u v c
    apply a.inj x f
    change atApp i x u = atApp i x v
    rw [← e, app_comp, app_comp, c]
  exact ⟨asIso p⟩

private theorem van_iso (e : Short i q) (h : Van N) : IsIso i := by
  refine isIso_flat i fun _ x f => ⟨e.inj x f, fun v =>
    (e.exact x v).mp ((h x).allEq ..)⟩

private theorem kernel_van (e : Short i q) (h : i = 0) : Van K := by
  have z : 𝟙 K = 0 := X.tailor.eq_of_flat _ _ fun _ x f _ => e.inj x f (by rw [h]; rfl)
  intro _ x
  have h (u : K.val.obj x) : u = 0 := eval_at x z u
  exact ⟨fun u v => (h u).trans (h v).symm⟩

/-- The residual presentation: two successive quotients of a line (or
general object) give a presentation of their difference by their relations. -/
private theorem residual (e : Short i q)
    {a : A ⟶ L} {p : L ⟶ M} (r : Short a p)
    {b : B ⟶ L} (t : Short b (p ≫ q)) : Thread A B K := by
  have z : Last (b ≫ p) q := by
    refine ⟨?_, e.onto⟩
    intro _ x v
    constructor
    · obtain ⟨u, rfl⟩ := r.onto x v
      intro hv
      obtain ⟨w, rfl⟩ := (t.exact x u).mp hv
      exact ⟨w, rfl⟩
    · rintro ⟨u, rfl⟩
      exact (t.exact x _).mpr ⟨u, rfl⟩
  obtain ⟨g, h, o⟩ := emerge z e
  obtain ⟨d, c⟩ := X.tailor.liftKer t (u := a) (by rw [← Category.assoc, r.w]; simp)
  refine ⟨d, g, X.tailor.last_of_flat _ _ ?_, ?_⟩
  · intro _ x f
    refine ⟨fun v => ?_, o x⟩
    have inj : Function.Injective (atApp i x) := e.inj x f
    change atApp g x v = 0 ↔ v ∈ Set.range (atApp d x)
    rw [← inj.eq_iff, map_zero, ← app_comp, h, app_comp, r.toLast.atExact x, ← c]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, t.inj x f hu⟩,
      fun ⟨u, hu⟩ => ⟨u, congrArg (atApp b x) hu⟩⟩
  · intro _ x f u v h
    apply r.inj x f
    rw [← c]
    exact congrArg (atApp b x) h

end

variable {X : Pane k} {M : EQC X.gd} {s t : EStamp X.gd} {L P : ELine X.gd}

private theorem restrict_iso (e : Slice M L s) :
    Nonempty ((L.pull s.incGD).sheaf ≅ (EQC.pull s.incGD).obj M) := by
  obtain ⟨p, h⟩ := e.pull s.incGD
  have z : ann h.onto = ⊥ := by
    rw [(slice_iff h.onto _).mp h]
    exact QIdeal.ext fun x => x.property
  have : IsIso p := isIso_points p (fun _ x => bijective_zero h.onto z x)
  exact ⟨asIso p⟩

private theorem supp_full (e : M ≅ L.sheaf) : supp M = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) ((supp_line L).ge.trans (supp_onto (Onto.iso e)))

private theorem van_supp (h : Van M) : X.Thin (supp M) := by
  refine ⟨_, X.empty, ?_⟩
  rintro _ ⟨K, _, _, x, rfl, n⟩
  exact (not_subsingleton_iff_nontrivial.mpr n (h x)).elim

private theorem exclude (st : Strict X) (e : M ≅ L.sheaf) (h : X.Thin (supp M)) :
    False := by
  obtain ⟨d, c, r⟩ := h
  rw [supp_full e] at r
  have := st.ne
  obtain ⟨x, hx⟩ := (X.thin c).nonempty
  exact hx (r trivial)

private theorem thin_slice (c : Cut X s) (e : Slice M L s) : X.Thin (supp M) := by
  refine c.thin.mono ?_
  rintro _ ⟨K, _, _, x, rfl, n⟩
  by_contra h
  refine not_subsingleton_iff_nontrivial.mpr n (Sleep.slice_zero e x ?_)
  intro p
  rw [Subsingleton.elim p ⊥]
  exact h

variable [Sleep.AtlasInput k] [ChartedAPI k] [ChartedExtra k]

private theorem slice_short (c : Cut X s) {p : L.sheaf ⟶ M}
    (h : Last (times s L.sheaf) p) : Short (times s L.sheaf) p :=
  let ⟨_, d, b⟩ := c.thin
  ⟨h, fun _ => Sleep.times_inj d b⟩

variable [CladAPI k]

private theorem slice_van (f : Fair X) (c : Cut X s) (e : Slice M L s) (v : Van M) :
    X.price L - X.price (L.mul s.L) = 0 := by
  obtain ⟨p, h⟩ := e
  have := van_iso (slice_short c h) v
  exact sub_eq_zero.mpr (f.iso (asIso (times s L.sheaf)).symm)

private theorem slices (f : Fair X) (c : Cut X s) (d : Cut X t)
    (a : Seen X L) (b : Seen X P) (e : Slice M L s) (g : Slice M P t) :
    X.price L - X.price (L.mul s.L) = X.price P - X.price (P.mul t.L) := by
  obtain ⟨p, h⟩ := g
  have j : Last (times s P.sheaf) p :=
    (slice_iff h.onto _).mpr (QIdeal.ext (fun x => slice_ann e x))
  obtain ⟨i⟩ := kernel_iso (slice_short d h) (slice_short c j)
  have v := f.iso (L := P.mul t.L) (M := P.mul s.L) i
  obtain ⟨r⟩ := restrict_iso e
  obtain ⟨r'⟩ := restrict_iso ⟨_, j⟩
  rw [v]
  exact f.clip c a b (r ≪≫ r'.symm)

private theorem agree (st : Strict X) (f : Fair X) {x y}
    (p : Band X M x) (q : Band X M y) : x = y := by
  rcases p with v | ⟨_, _, e⟩ | ⟨c, a, e⟩ <;> rcases q with v | ⟨_, _, g⟩ | ⟨d, b, g⟩
  · rfl
  · exact (exclude st g (van_supp v)).elim
  · exact (slice_van f d g v).symm
  · exact (exclude st e (van_supp v)).elim
  · exact f.iso (e.symm ≪≫ g)
  · exact (exclude st e (thin_slice d g)).elim
  · exact slice_van f c e v
  · exact (exclude st g (thin_slice c e)).elim
  · exact slices f c d a b e g

end Blade

/-!
## Split a band
-/

section Split

variable {C : Clock k} {i : C.I} {K M N : i.sheaves} {L : ELine i.room.gd}

private def Split (i : C.I) (K N : i.sheaves) (x : i.atAge.V) :=
  Next i (fun j u => ∃ l r, Band j.atAge (u.pull.obj K) l ∧
    Band j.atAge (u.pull.obj N) r ∧ u.push x = l + r)

variable [Sleep.AtlasInput k] [ChartedAPI k] [ChartedExtra k] [CladAPI k] [Kindle C]

/-- Price a two-line presentation of a clad piece with thin support. -/
private theorem relation_price (f : ∀ i : C.I, Fair i.atAge)
    (k : Clad i.room K) (t : i.room.Thin (supp K))
    {A B : ELine i.room.gd} (a : Seen i.atAge A) (b : Seen i.atAge B)
    (e : Thread A.sheaf B.sheaf K) :
    Next i (fun j u => Band j.atAge (u.pull.obj K)
      (u.push (i.atAge.price B - i.atAge.price A))) := by
  obtain ⟨d, p, r⟩ := e
  refine Next.map (cyclic_thin r.onto k.toCoat t) ?_
  rintro j u ⟨s, c, g⟩
  obtain ⟨h⟩ := kernel_iso (r.pull u.toArrow k) (slice_short c g)
  rw [map_sub, u.pay a, u.pay b, (f j).iso (L := A.pull u.gd)
    (M := (B.pull u.gd).mul s.L) h]
  exact .slice c (u.seen b) ⟨_, g⟩

private theorem split_slice (f : ∀ i : C.I, Fair i.atAge)
    (e : Thread K M N) (n : Clad i.room N)
    {s} (c : Cut i.atAge s) (a : Seen i.atAge L) (h : Slice M L s) :
    Split i K N (i.atAge.price L - i.atAge.price (L.mul s.L)) := by
  have tm := thin_slice c h
  have m := (Band.slice c a h).clad
  have k := e.clad m n
  obtain ⟨p, r⟩ := h
  obtain ⟨d, q, z⟩ := e
  have tk := tm.mono (supp_short z m.toCoat n)
  refine Next.then (cyclic_thin (r.onto.comp z.onto) n.toCoat
    (tm.mono (supp_onto z.onto))) ?_
  rintro j u ⟨t, g, w⟩
  have rel := residual (z.pull u.toArrow n) ((slice_short c r).pull u.toArrow m)
    (slice_short g w)
  have d' := (tk.pull u.toArrow).mono (supp_pull u.gd K).le
  refine Next.map (relation_price f (k.pull u.toArrow) d' (u.seen (a.mul c.seen))
    ((u.seen a).mul g.seen) rel) ?_
  intro l v b
  have bn := Band.slice g (u.seen a) ⟨_, w⟩
  refine ⟨_, _, b, bn.pull v.toRise, ?_⟩
  change v.push (u.push _) = _
  rw [← map_add, map_sub u.push, u.pay a, u.pay (a.mul c.seen)]
  congr 1
  abel

private theorem split_line (st : Strict i.atAge)
    (e : Thread K L.sheaf N) (n : Clad i.room N)
    (full : i.room.Full) (a : Seen i.atAge L) :
    Split i K N (i.atAge.price L) := by
  obtain ⟨d, p, z⟩ := e
  rcases dichotomy st n.toCoat with h|h
  · have := isIso_full z.onto n.toCoat h
    have v := kernel_van z ((cancel_mono p).mp (by rw [z.w]; simp))
    exact Next.now ⟨_, _, Band.van v, Band.line full a (asIso p).symm,
      (zero_add _).symm⟩
  · refine Next.map (cyclic_thin z.onto n.toCoat h) ?_
    rintro j u ⟨s, c, r⟩
    obtain ⟨g⟩ := kernel_iso (z.pull u.toArrow n) (slice_short c r)
    exact ⟨_, _, .line (full.pull u.toArrow) ((u.seen a).mul c.seen) g,
      .slice c (u.seen a) ⟨_, r⟩, by rw [u.pay a]; abel⟩

private theorem scissors (st : ∀ i : C.I, Strict i.atAge)
    (f : ∀ i : C.I, Fair i.atAge) : Scissors C := by
  constructor
  · rintro i K M N e n _ (v|⟨full, a, g⟩|⟨c, a, h⟩)
    · obtain ⟨_, _, z⟩ := e
      exact Next.now ⟨_, _, .van (kernel_van z (v.eq ..)), .van (v.quotient z.onto),
        (zero_add _).symm⟩
    · obtain ⟨_, _, z⟩ := e
      exact split_line (st i) ⟨_, _, z.transport g⟩ n full a
    · exact split_slice f e n c a h
  · intro i _ _ _ b d
    exact Next.now (agree (st i) (f i) b d)

end Split

/-!
## The engine
-/

section Result

public theorem hearth (k : Type) [Field k] [ChartedAPI k] [ChartedExtra k]
    [Sleep.AtlasInput k] [CladAPI k] [GD.ThinsAPI k] : HearthAPI k where
  detect C _ h s f := by
    refine ⟨?_, scissors s f⟩
    rcases h with h|h
    · exact slim_forge h
    · let : Fuel C := Hearth.fuel h s
      exact fat_strict h s

public theorem engine (k : Type) [Field k] [ChartedAPI k] [ChartedExtra k]
    [Sleep.AtlasInput k] [CladAPI k] [GD.ThinsAPI k] : EngineAPI k where
  slim C _ :=
    letI : Hearth C := Fuel.hearth
    slim_forge
  fat _ := fat_flight
  detect C _ := by
    let : Hearth C := Fuel.hearth
    exact (hearth k).detect C

end Result

end OAI.NumberTheory.Langlands.AG.Dormant.Mill
