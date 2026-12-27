module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Routes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTrunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedTrunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.AdicTensor

/-!
# General geometric reductions

* open-closed,
* composition via base change on fibers,
* projection and finite fields,
* arbitrary compactifiable via line.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo

open Box CategoryTheory
variable {k : Type} [Field k] [Finite k] {p : Nat.Primes}
  {X Y Z : Land} {A B C : Box X} {t : A ⟶ A}

theorem chi_comp {f : X ⟶ Y} {g : Y ⟶ spec k} (v : (spec k).Inv p)
    (hg : Compact g) (hfg : Compact (f ≫ g)) (a : Primary p A) (t : A ⟶ A) :
    chi p (km (f ≫ g) t) = chi p (km g (km f t)) :=
  let e := K_comp v hg hfg
  chi_iso p (e.deg a) (e.natural a a t).symm

theorem chi_bc {f : X ⟶ Y} {j : spec k ⟶ Y}
    {s : Z ⟶ X} {g : Z ⟶ spec k}
    (v : Y.Inv p) (hf : Compact f) (sq : PB s g f j)
    (a : Primary p A) (t : A ⟶ A) :
    chi p (pb j (km f t)) = chi p (km g (pb s t)) :=
  let e := K_bc v hf sq
  chi_iso p (e.deg a) (e.natural a a t).symm

theorem fiber {f : X ⟶ Y} (v : Y.Inv p) (hf : Compact f) (a : Primary p A)
    (j : spec k ⟶ Y)
    (h : ∀ {Z : Land} {s : Z ⟶ X} {g : Z ⟶ spec k}, PB s g f j →
      TraceFormula p g (pb s t)) :
    chi p (pb j (km f t)) = ∑ᶠ s : Samples f j, chi p (pb s.1 t) := by
  obtain ⟨Z,s,g,q⟩ := hf.ft.pb j
  rw [chi_bc v hf q a]
  refine (h q).trans ?_
  rw [← finsum_comp_equiv q.sections]
  refine finsum_congr fun i => ?_
  change _ = chi p (pb (i.1 ≫ s) t)
  exact congrArg (chi p) (comp_pb i.1 s t).symm

variable {f : X ⟶ spec k}

theorem mult {D : Box (spec k)} (v : (spec k).Inv p) (hf : Compact f)
    (a : Adic p A) (d : Adic p D)
    (s : A ⟶ A) (u : D ⟶ D) :
    chi p (km f (tensorHom p s (pb f u))) = chi p (km f s) * chi p u :=
  let e := K_projection v hf
  (chi_iso p (e.deg a.primary d.primary)
    (e.natural a.primary d.primary a.primary d.primary s u).symm).trans
    (chi_tensorHom ((a.K v hf).cofin (pt k)) (d.cofin _) _ _)

theorem comp {g : Y ⟶ X} {B : Box Y} {t : B ⟶ B} (v : (spec k).Inv p) (hf : Compact f)
    (hc : Compact (g ≫ f)) (a : Primary p B)
    (h : TraceFormula p f (km g t))
    (j : ∀ (s : Sections f) {Z : Land} {x : Z ⟶ Y} {r : Z ⟶ spec k}, PB x r g s.1 →
      TraceFormula p r (pb x t)) :
    TraceFormula p (g ≫ f) t := by
  have := hf.ft.finite_sections
  let := Fintype.ofFinite (Sections f)
  have (s : Sections f) := hc.of_comp.ft.finite_samples s.1
  let (s : Sections f) := Fintype.ofFinite (Samples g s.1)
  unfold TraceFormula at *
  rw [chi_comp v hf hc a, h, ← finsum_comp_equiv (Samples.comp g f _),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiber (v.pull f) hc.of_comp a _ (j s), finsum_eq_sum_of_fintype]
  rfl

theorem cnst_iff (_v : (spec k).Inv p) (hf : Compact f) :
    TraceFormula p f (𝟙 (U p X)) ↔
      chi p (𝟙 (K! f (U p X))) = (Nat.card (Sections f) : ℚ_[p]) := by
  have := hf.ft.finite_sections
  have e (s : Sections f) : chi p (pb s.1 (𝟙 (U p X))) = 1 := by
    rw [pb_id]
    exact chi_unit_id p
  let := Fintype.ofFinite (Sections f)
  rw [TraceFormula, km_id, finsum_congr e, finsum_eq_sum_of_fintype]
  simp [Nat.card_eq_fintype_card]

theorem zero (t : A ⟶ A) (z : t = 0) : TraceFormula p f t := by
  simp [TraceFormula, z]

theorem empty (t : A ⟶ A) (z : IsEmpty X.scm) : TraceFormula p f t :=
  have w : Limits.IsZero A := isZero_iff.mpr fun x => isEmptyElim x.top
  zero _ (w.eq_of_src ..)

theorem iso (v : (spec k).Inv p) (a : Primary p A) [IsIso f] :
    TraceFormula p f t := by
  let : Unique (Sections f) :=
    ⟨⟨⟨inv f, IsIso.inv_hom_id f⟩⟩, fun s =>
      Subtype.ext ((cancel_mono f).mp (s.2.trans (IsIso.inv_hom_id f).symm))⟩
  let i := 𝟙 (spec k)
  have sq : PB (inv f) i f i := PB.of_horiz_isIso (by simp [i])
  rw [TraceFormula, finsum_unique]
  have d := chi_bc v (Proper.of_iso f).compact sq a t
  unfold i at d
  rw [id_pb] at d
  let u := K_id v
  have b := a.pull (inv f)
  exact d.trans (chi_iso p (u.deg b) (u.natural b b _).symm)

section
variable (v : (spec k).Inv p) (hf : Compact f)
    {j : Y ⟶ X} {i : Z ⟶ X} (hj : Op j) (hi : Cl i) (e : Set.range i = (Set.range j)ᶜ)
    (a : Adic p A) (d : Deg 0 t)
include v hf hj hi e a d

theorem cut :
    chi p (km f t) = chi p (km (j ≫ f) (pb j t)) + chi p (km (i ≫ f) (pb i t)) := by
  obtain ⟨_,_,_,q,k⟩ := exists_K_triangle_endo v hf hj hi e a.primary
  obtain ⟨x,y,z⟩ := k t d
  exact q.chi (((a.pull j).K v (hf.pre_op hj)).cofin (pt _))
    ((a.K v hf).cofin _)
    (((a.pull i).K v (hf.pre_imm hi.imm)).cofin _)
    x.symm y.symm z.symm

omit v a d in
theorem split :
    ∑ᶠ s : Sections f, chi p (pb s.1 t) =
      (∑ᶠ s : Sections (j ≫ f), chi p (pb s.1 (pb j t))) +
      (∑ᶠ s : Sections (i ≫ f), chi p (pb s.1 (pb i t))) := by
  have := (hf.pre_op hj).ft.finite_sections
  have := (hf.pre_imm hi.imm).ft.finite_sections
  let := Fintype.ofFinite (Sections (j ≫ f))
  let := Fintype.ofFinite (Sections (i ≫ f))
  rw [← finsum_comp_equiv (Samples.split hj.imm hi.imm e f _),
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun s _ => ?_
    change chi p (pb (s.1 ≫ j) t) = _
    exact congrArg (chi p) (comp_pb s.1 j t)
  · refine Finset.sum_congr rfl fun s _ => ?_
    change chi p (pb (s.1 ≫ i) t) = _
    exact congrArg (chi p) (comp_pb s.1 i t)

theorem open_iff (h : TraceFormula p (i ≫ f) (pb i t)) :
    TraceFormula p (j ≫ f) (pb j t) ↔ TraceFormula p f t := by
  rw [TraceFormula, TraceFormula, cut v hf hj hi e a d, split hf hj hi e, h, add_left_inj]

end

theorem of_connected (v : (spec k).Inv p) (hf : Compact f) (hA : Adic p A) (ht : Deg 0 t)
    (h : ∀ {Y : Land} (g : Y ⟶ X), Op g → Cl g → ConnectedSpace Y.scm →
      TraceFormula p (g ≫ f) (pb g t)) :
    TraceFormula p f t := by
  rw [← id_pb t]
  refine X.connected_induction (fun _ g => TraceFormula p (g ≫ f) (pb g t))
    (fun _ _ _ _ => empty _) @h (fun _ _ _ g i j o _ _ hi hj _ e w w' => ?_)
  rw [comp_pb] at w w'
  exact (open_iff v (hf.pre_op o) hj hi e (hA.pull g) (ht.pb g) w).mp w'

private theorem off {u : B ⟶ B} (s : Sidestep u) :
    Sidestep (km f (tensorHom p t u)) := by
  rw [tensorHom, km_comp]
  exact s.map ((km f).comp (whiskerLeft p A))
    (fun _ d => (d.whiskerLeft p A).km f) (by simp) (by simp) _
    (fun _ d => by rw [AddMonoidHom.comp_apply, ← km_comp, ← km_comp, exchange_right t d])

theorem point {L : Type} [Field L] [Finite L]
    {f : spec L ⟶ spec k} {A : Box (spec L)} {t : A ⟶ A}
    (v : (spec k).Inv p) (a : Adic p A) : TraceFormula p f t := by
  by_cases h : Function.Bijective f.ring
  · have := ff_iso h
    exact iso v a.primary
  have : IsEmpty (Sections f) := ⟨fun s => h (ff_of_section s)⟩
  rw [TraceFormula, finsum_of_isEmpty]
  obtain ⟨_, _, u, w⟩ := Beat.syncopate p f h
  have c := (ff_maps f).1.proper.compact
  rw [← mul_eq_zero_iff_right u.audible, ← mult v c a u.V.adic]
  exact (off w).chi ((a.tensor (u.V.adic.pull f)).K v c)

/-- The trace property of a space (all adic coefficients and degree-zero endos). -/
@[expose] def Broadcast (p : Nat.Primes) (f : X ⟶ spec k) : Prop :=
  ∀ ⦃A : Box X⦄ ⦃t : A ⟶ A⦄, Adic p A → Deg 0 t → TraceFormula p f t

theorem routes (v : (spec k).Inv p) : Routes (k := k) (Broadcast p) where
  empty _ _ h _ t _ _ := empty t h
  glue {_ _ _ _ j i} c hj hi e oj oi _ _ a d :=
    (open_iff v c hj hi e a d (oi (a.pull i) (d.pb i))).mp (oj (a.pull j) (d.pb j))
  point _ _ _ a _ := point v a
  proj {_ _ u g} c cg h r _ _ a d :=
    comp v cg c a.primary (h (a.K (v.pull g) c.of_comp) (d.km u)) (fun s _ {x} {_} b =>
      r s b (a.pull x) (d.pb x))

theorem of_finMap (v : (spec k).Inv p) (hf : FinMap f) (hA : Adic p A) (ht : Deg 0 t) :
    TraceFormula p f t :=
  (routes v).fin hf hA ht

/-! ## Reduction on the line -/

theorem no_samples [IsEmpty (Sections f)] :
    TraceFormula p f t ↔ chi p (km f t) = 0 := by
  rw [TraceFormula, finsum_of_isEmpty]

theorem chi_switch {n : ℤ} {u : A ⟶ B} {s : B ⟶ B} [IsIso u]
    (d : Deg n u) (h : u ≫ s = t ≫ u) :
    chi p (km f t) = Plate.tw n (chi p (km f s)) :=
  chi_iso_tw p (d.km f) (by rw [← km_comp, ← km_comp, h])

theorem chi_switch₀ {u : A ⟶ B} {s : B ⟶ B} [IsIso u]
    (d : Deg 0 u) (h : u ≫ s = t ≫ u) :
    chi p (km f t) = chi p (km f s) :=
  chi_switch d h

theorem chi_triangle (v : (spec k).Inv p) (hf : Compact f)
    (a : Adic p A) (b : Adic p B) (c : Adic p C)
    {i : A ⟶ B} {j : B ⟶ C} {r} (q : Triangle i j r) {u : B ⟶ B} {w : C ⟶ C}
    (x : i ≫ u = t ≫ i) (y : j ≫ w = u ≫ j) (z : r ≫ t = w ≫ r) :
    chi p (km f u) = chi p (km f t) + chi p (km f w) :=
  (q.km f).chi ((a.K v hf).cofin (pt k)) ((b.K v hf).cofin _) ((c.K v hf).cofin _)
    (by rw [← km_comp, ← km_comp, x]) (by rw [← km_comp, ← km_comp, y])
    (by rw [← km_comp, ← km_comp, z])

/-- The missing case is a line-piece without points, lisse
cofinite ordinary (voice). -/
@[expose] def Muted (p : Nat.Primes) (f : X ⟶ spec k) : Prop :=
  ∀ (A : Voice p X) (t : A.Raw A), chi p (km f (dcl t)) = 0

theorem Muted.single (h : Muted p f)
    (a : Adic p A) (d : Deg 0 t) (l : A.Lisse) {n} (s : A.Single n) :
    chi p (km f t) = 0 := by
  let V : Voice p X := {
    box := A.Hi n
    lives := l.lives_Hi n
    single := A.rawSingle_Hi n
    fin := fun x => ((a.Hi n).cofin x).of_injective ((A.zeroD_Hi n).bij_classIso x).1 }
  have := s.iso_toHi
  rw [chi_switch s.le.deg_toHi (s.le.toHi_nat s.le d (add_zero _)).symm,
    h V (HiMap n n t), Plate.tw_zero]

theorem Muted.lisse (v : (spec k).Inv p) (hf : Compact f)
    (h : Muted p f) (a : Adic p A) (d : Deg 0 t) (l : A.Lisse) :
    chi p (km f t) = 0 := by
  obtain ⟨n,b⟩ := a.bddAbove
  refine bounded_induction
    (fun B => Adic p B → B.Lisse → ∀ (t : B ⟶ B), Deg 0 t → chi p (km f t) = 0)
    ?_ ?_ b a l t d
  · intro _ z _ _ t _
    rw [z.eq_of_src t 0, map_zero, map_zero]
  · intro B i b ih a l t d
    let j := i-1
    have z := ih (a.τle j) (l.τle j) _ (d.τleMap j j)
    have z' := h.single (a.τgt j) (d.τgtMap j j) (l.τgt j) b.single_topQuot
    rw [chi_triangle v hf (a.τle j) a (a.τgt j) (τtriangle j B)
      (d.τin_nat (add_zero j).le).symm (d.τout_nat (add_zero j).le) (τδ_nat₀ d _), z, z', add_zero]

open AlgebraicGeometry in
theorem reduction (v : (spec k).Inv p)
    (h : ∀ {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
      [IsDomain R] [IsIntegrallyClosed R] {j : spec R ⟶ affine Unit (spec k)},
      Op j → IsEmpty (Sections (j ≫ lane k)) → Muted p (j ≫ lane k))
    (hf : Compact f) : Broadcast p f := by
  refine (routes v).done ?_ hf
  intro A t a d
  obtain ⟨V,i,oi,_,z⟩ := lane.clear (k := k)
  have := affine_integral (k := k) Unit
  have := isIntegral_of_isOpenImmersion i.scm
  obtain ⟨W,r,o,_,l⟩ := a.strat i inferInstance
  obtain ⟨R,_,_,_,b,ob,_,_⟩ := lane.aff (o.comp oi)
  let j := b ≫ r ≫ i
  have oj : Op j := ob.comp (o.comp oi)
  obtain ⟨Z,c,u,e⟩ := oj.complement
  have g := lane.chart (k := k)
  have : Nonempty (spec R).scm := inferInstanceAs (Nonempty (Spec (.of R)))
  have hz := (routes v).low (g.compact.pre_imm u.imm) (lane.tiny u e) (a.pull c) (d.pb c)
  refine (open_iff v g.compact oj u e a d hz).mp ?_
  have : IsEmpty (Sections (j ≫ lane k)) :=
    ⟨fun s => z.false (Samples.map (b ≫ r) (i ≫ lane k) _ s)⟩
  exact no_samples.mpr ((h oj this).lisse v (g.compact.pre_op oj)
    (a.pull j) (d.pb j) (l.pull b))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
