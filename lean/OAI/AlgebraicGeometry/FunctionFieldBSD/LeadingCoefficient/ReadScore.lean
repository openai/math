module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Level
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Score
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Splits
import OAI.NumberTheory.Transcendence.Geo.Cx.ModCone

/-!
# Extract the leading valuation at finite level

Here arithmetic data on the frame are combined with a numeric Score.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function OAI.NumberTheory.Transcendence Cx Sel
open AddCommGroup (primaryComponent)

variable {X Y Q S : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Q] [AddCommGroup S]
    {F : Frame} {ℓ m r c t : ℕ}

private lemma mf_les (X : Cx) (n : ℕ) :
    LES (fiber.π (n • Hom.id X)).H (fun _ => n • AddMonoidHom.id _) (fiber.δ _) := by
  simpa only [show (n • Hom.id X).H = _ from funext fun i => (Hom.nsmul_H ..), Hom.id_H]
    using fiber.les (n • Hom.id X)

variable {ar : Cx} {d : ar.H 2 →+ Y →+ Circ}

private lemma top [Fact ℓ.Prime] [Module.Finite ℤ Y] (van : Subsingleton (ar.H 3))
    (sp : Flat.Splits d) (small : len ℓ (tor Y) ≤ m) :
    len ℓ ((ar.mf (ℓ^m)).H 3) = len ℓ (tor Y) := by
  have les := mf_les ar (ℓ^m)
  obtain ⟨e⟩ := sp.coker (ℓ^m) _ (les.right (show 2+1=3 from rfl))
    (surj_of_exact_zero (les.left _) van)
  obtain ⟨fin,h⟩ := len_layer_tor small
  rw [len_congr ℓ e.toEquiv,← h]
  change len ℓ (layer ℓ m Y →+ Circ) = _
  unfold len
  rw [Circ.card_hom]

private lemma eval (sp : Flat.Splits d) (n : ℕ) [NeZero n] (y : Fin r → Y) (hy : BasisMod y) :
    ∃ ev : (ar.mf n).H 2 →+ (Fin r → ZMod n), Surjective ev ∧
      (∀ z, ev (fiber.δ _ (show 1+1=2 from rfl) z) = 0) ∧
      ∀ a i, Circ.frac n (ev a i) = d ((fiber.π _).H 2 a) (y i) := by
  have les := mf_les ar n
  obtain ⟨p,sur,tr⟩ := sp.tors n _ (les.mid 2)
  refine ⟨(AddMonoidHom.pi fun i => AddMonoidHom.eval (y i)).comp p,
    ?_, fun z => funext fun i => Circ.frac_injective n ?_,fun a i => tr a (y i)⟩
  · rw [AddMonoidHom.coe_comp]
    refine Surjective.comp ?_ sur
    intro u
    obtain ⟨b,hb⟩ := hy
    exact ⟨((b.constr ℤ u).comp (modTor Y)).toAddMonoidHom, funext fun i =>
      show (b.constr ℤ u) (modTor Y (y i)) = _ from by rw [hb,Module.Basis.constr_basis]⟩
  · change Circ.frac n (p _ (y i)) = Circ.frac n 0
    rw [tr, (les.left (show 1+1=2 from rfl)).apply_apply_eq_zero, map_zero,map_zero]
    rfl

private lemma move {A E A' E' G : Type*} [AddCommGroup A] [AddCommGroup E]
    [AddCommGroup A'] [AddCommGroup E'] [AddCommGroup G]
    {ι : A →+ G} {β : A →+ E} (p : Probes ℓ m ι β)
    (a : A' ≃+ A) (e : E' ≃+ E) :
    Probes ℓ m (ι.comp a.toAddMonoidHom)
      (e.symm.toAddMonoidHom.comp (β.comp a.toAddMonoidHom)) where
  primary := p.primary
  inj := p.inj.comp a.injective
  range x := by rw [p.range, a.surjective.exists]; rfl
  kernel x := by
    change e.symm (β (a x)) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective]
    exact p.kernel (a x)

/-- Arithmetic observation at a finite m. Here u is
the observed score minus local+r*m correction plus top. -/
def Readout (S : Type*) [AddCommGroup S] (ℓ r m : ℕ) (x y reg u : ℤ) : Prop :=
  ∀ t : ℕ, 12*t < m → m.sqrt ≤ t → 1 < m →
    reg + m.sqrt * r ≤ t → y ≤ t →
    ((Finite (primaryComponent S ℓ) ∧ len ℓ (primaryComponent S ℓ) ≤ t) ∨
      u + x + m.sqrt * r ≤ t) →
    Finite (primaryComponent S ℓ) ∧ u = len ℓ (primaryComponent S ℓ) - x + reg

theorem readScore [Fact ℓ.Prime] [Module.Finite ℤ Y] [Finite Q]
    [Module.IsTorsionFree ℤ (F.ar.H 0)]
    (h : X →+ Y →+ ℚ) (x : Fin r → X) (y : Fin r → Y)
    (hx : BasisMod x) (hy : BasisMod y) (hd : rawDet h x y ≠ 0)
    (i : F.ar.H 0 →+ X) (loc : X →+ Q) (bd : Q →+ F.ar.H 1) (down : F.ar.H 1 →+ S)
    (hi : Injective i) (ex : Exact i loc) (eq : Exact loc bd)
    (ed : Exact bd down) (sur : Surjective down)
    (hq : ∀ z ∈ primaryComponent Q ℓ, ℓ^m.sqrt • z = 0)
    (van : Subsingleton (F.ar.H 3)) (good : F.Good)
    (d : F.ar.H 2 →+ Y →+ Circ) (sp : Flat.Splits d)
    (trace : ∀ z v, d (Frame.cup good (ℓ^m) (show 0+2=2 from rfl) z) v =
      ↑(h (i z) v / ((ℓ^m : ℕ) : ℚ)))
    {w u : ℤ} (sc : Score F ℓ m w)
    (hu : u = w + len ℓ (tor Y) - len ℓ Q - m*r) :
    Readout S ℓ r m (len ℓ (tor X)) (len ℓ (tor Y)) (padicValRat ℓ (rawDet h x y)) u := by
  intro t ht hc hm sm yt
  have sq : 2*m ≤ m^2 := by rw [pow_two]; gcongr; omega
  obtain ⟨e,bock⟩ := Kummer.compare good (ℓ^m)
  change ∀ j, _ ≃+ (runCx F ℓ m m).H j at e
  change ∀ a, Kummer.β (Wt F (probe ℓ m)) (ℓ^m) (e 1 (fiber.δ _ (show 0+1=1 from rfl) a)) =
    e 2 (Frame.cupMod good (ℓ^m) (show 0+2=2 from rfl) a) at bock
  have base := sc.profile m (by omega) (by omega)
  have fin := base.fin
  have high := (sc.profile _ (by omega) le_rfl).fin
  have fa j : Finite ((F.ar.mf (ℓ^m)).H j) := Finite.of_injective _ (e j).injective
  have topm := (len_bijective ℓ (e 3).bijective).symm.trans (top van sp (by omega))
  have topn := (Kummer.reduction _ (by omega) sq
    (fun k a b => (sc.profile k a b).high)
    (topm.trans_lt (by omega))).trans topm
  have val := sc.value
  rw [net,topn] at val
  rw [hu, ← val, sub_add_cancel]
  obtain ⟨ev,evsur,evj,pair⟩ := eval sp (ℓ^m) y hy
  obtain ⟨_,probe⟩ := Kummer.probes _ (by omega) sq (fun k a b => (sc.profile k a b).low)
  have les := mf_les F.ar (ℓ^m)
  refine level h x y hx hd i loc bd down hi ex eq ed sur hq _ _ _
    (les.right (show 0+1=1 from rfl)) (les.left _) (les.mid _) (les.right (show 1+1=2 from rfl))
    ev evsur evj (Kummer.kill _ _ _) ?_ _ _ (move probe (e 1) (e 2)) ?_ hc ht sm
  · rw [len_bijective ℓ (e 1).bijective, len_bijective ℓ (e 2).bijective, base.euler,topm]
    gcongr
  · intro z j
    rw [pair,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom,AddEquiv.coe_toAddMonoidHom,bock,
      AddEquiv.symm_apply_apply]
    exact trace z (y j)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
