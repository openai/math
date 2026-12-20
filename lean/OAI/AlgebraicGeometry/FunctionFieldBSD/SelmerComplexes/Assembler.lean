module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Package
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Sequence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Wide

/-!
# Assemble the arithmetic package
-/

public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
open La

variable {X Y Y₀ : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Y₀]

private lemma post (e : Y₀ ≃+ Y)
    {d : X →+ Y₀ →+ Circ} (hd : Flat.Splits d) :
    ∃ d' : X →+ Y →+ Circ, Flat.Splits d' ∧ ∀ x y, d' x (e y) = -(d x y) := by
  let g : (Y₀ →+ Circ) ≃+ (Y →+ Circ) :=
    e.addMonoidHomCongrLeft.trans (.neg _)
  refine ⟨g.toAddMonoidHom.comp d, ⟨g.surjective.comp hd.surj,?_⟩,?_⟩
  · intro n hn x hx
    obtain ⟨z,hz,he⟩ := hd.divide n hn x (g.map_eq_zero_iff.mp hx)
    exact ⟨z,g.map_eq_zero_iff.mpr hz,he⟩
  · intro x y
    change -(d x (e.symm (e y))) = _
    rw [e.symm_apply_apply]

private lemma Low.tf {S : Cx} {T : Cx} {d : Cx.Hom S T}
    {loc : X →+ Y} (L : Low d loc)
    (tf : Module.IsTorsionFree ℤ loc.ker) :
    Module.IsTorsionFree ℤ ((Cx.fiber d).H 0) := by
  let i := L.inc.codRestrict loc.ker fun x => (L.exact_inc _).mpr ⟨_,rfl⟩
  exact Function.Injective.moduleIsTorsionFree i
    (fun _ _ hi => L.inj (congrArg Subtype.val hi)) (fun n x => map_zsmul i _ _)


universe u v

private lemma Low.assemble {R : Cx.{u}} {T : Cx.{v}} {f : Cx.Hom R T}
    {X₀ Q S : Type*} [AddCommGroup X₀] [AddCommGroup Q] [AddCommGroup S]
    {loc : X₀ →+ Q} (L : Low f loc)
    {G : Cx.{max u v}} {Φ} {res} {comm}
    (good : (Frame.mk (Cx.fiber f) G Φ res comm).Good)
    (negative : ∀ i, i < 0 → Subsingleton ((Cx.fiber f).H i))
    (high : ∀ i, 2 < i → Subsingleton ((Cx.fiber f).H i))
    (h : X →+ Y →+ ℚ) (tf : Module.IsTorsionFree ℤ loc.ker)
    (a : X₀ ≃+ X) (e : Y₀ ≃+ Y)
    (sha : (f.H 1).ker ≃+ S)
    {Z : Type*} [AddCommGroup Z] (w : Z →+ (Cx.fiber f).H 2) (hw : Function.Bijective w)
    (d : Z →+ Y₀ →+ Circ) (hd : Flat.Splits d)
    (form : ∀ b y, ∃ z : ℤ, h (a (L.inc b)) (e y) = (z : ℚ) ∧
      ∀ (n : ℕ) [NeZero n] x, w x = Frame.cup good n (show 0+2=2 from rfl) b →
        -(d x y) = Circ.frac n z) :
    Nonempty (Package (Frame.mk (Cx.fiber f) G Φ res comm) h Q S) := by
  let k := AddEquiv.ofBijective _ hw
  obtain ⟨d',hd',eq⟩ := post e (hd.pre k.symm)
  refine ⟨⟨good, negative, high, Low.tf L tf, a.toAddMonoidHom.comp L.inc,
    loc.comp a.symm.toAddMonoidHom, L.delta, sha.toAddMonoidHom.comp (Low.out _),
    a.injective.comp L.inj, ?_, ?_, ?_, sha.surjective.comp (Low.out_surj _), d', hd', ?_⟩⟩
  · intro x
    obtain ⟨x,rfl⟩ := a.surjective x
    change loc (a.symm (a x)) = 0 ↔ ∃ b, a (L.inc b) = a x
    simp_rw [a.symm_apply_apply, a.injective.eq_iff]
    exact L.exact_inc x
  · intro q
    change L.delta q = 0 ↔ ∃ x, loc (a.symm x) = q
    rw [a.surjective.exists]; simp_rw [a.symm_apply_apply]
    exact L.exact_delta q
  · intro x
    exact sha.map_eq_zero_iff.trans (L.exact_out x)
  · intro b y
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,hz,he⟩ := form b y
    exact ⟨z,hz, fun n _ => (eq _ _).trans (he n _ (k.apply_symm_apply _))⟩


attribute [local irreducible] Pocket.bank AbSh.coaugFrom Cx.fiber Cx.Hom.H Frame.cup

lemma Condition.assemble {p : ℕ} [Fact p.Prime] {A : AGp (Sp (G p))} (D : Condition A)
    {S : Type*} [AddCommGroup S] (h : X →+ Y →+ ℚ)
    (good : D.frame.Good) (high : ∀ i : ℤ, 3 ≤ i → Subsingleton (A.pocket.C.H i))
    (tf : Module.IsTorsionFree ℤ D.loc.ker)
    (a : A.ratPt ≃+ X) (e : Y₀ ≃+ Y)
    (sha : (D.diffMap.H 1).ker ≃+ S)
    (d : A.pocket.C.H 2 →+ Y₀ →+ Circ) (hd : Flat.Splits d)
    (form : ∀ b y, ∃ z : ℤ, h (a (D.low.inc b)) (e y) = (z : ℚ) ∧
      ∀ (n : ℕ) [NeZero n] x, D.wide.ar.H 2 x = Frame.cup good n (show 0+2=2 from rfl) b →
        -(d x y) = Circ.frac n z) :
    Nonempty (Package D.frame h D.Q S) := by
  exact Low.assemble D.low good D.sealAr.negative (fun i hi => by
    have : Subsingleton (A.compactFrame.ar.H i) := high i (by omega)
    exact (D.bijective_wide hi.le).2.subsingleton) h tf a e sha _ (D.bijective_wide le_rfl) d hd form

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
