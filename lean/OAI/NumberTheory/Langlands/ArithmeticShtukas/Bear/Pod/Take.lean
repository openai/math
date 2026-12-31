module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Rays.RaySky
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause

/-! Funding serves the minted row's liabilities on a ray. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache Flight CoinSky

open scoped Ac

namespace Pod
variable {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {b : ℕ}
  {M : Type} [GeneralizedBooleanAlgebra M] {v : U.seed.Obj} {P : Pod U M v}
  {X : ((U.stage L).sec c).C.Obj} {a : X ⟶ ((U.stage L).gen c).obj v}
  {Y : Mint U.heart} {d : U.Sightline L c Y}
  {ρ : Tick → U.test.Packet} {T : (U.test.Rep Y.metal.C).Obj}
  {q : M → ((U.look Y L c).h.obj X ⟶ T)}
  {Ω : M}

private theorem load {A B : Ac} [Abel A] [Measured A] [LengthComplete A] [Abel B] [Measured B]
    {V S : A} {cash : M → Mor V S} {K μ}
    (h : Assembly Ω K μ cash) {F : AF A B} (s : F.Scales 1)
    {C D} {pay : M → Mor C D}
    (i : IsoA C (F V)) (j : IsoA D (F S))
    (eq : ∀ m, i.hom ≫ₐ F.map (cash m) = pay m ≫ₐ j.hom) :
    ∃ K, Assembly Ω K μ pay := by
  refine ⟨_, Pair.recast_assembly_of (Pair.carry_assembly h s) i j.symm (fun _ => rfl) ?_⟩
  intro m
  rw [← Mor.seq_assoc, eq, Mor.seq_assoc]
  simp

variable [CanvasLaw] [SkyAPI] [LengthComplete U.heart.C]

theorem take (u : U.Valid L b) (up : c.up)
    (y : Y.Good 1) (g : P.Ready Ω) (r : Rays U L ρ)
    {p : Tick} (left : p ≤ 0) (ok : ∀ x, p ≤ x → P.ok (ρ x))
    (t : ∀ w h, P.ok w → P.Through a d T q w h)
    (ch : ∀ m, m ≤ Ω → P.Challenge a ρ m) :
    letI := y.metal.integral.iMeasured
    (Rays.sky U Y ρ).Lit p ((U.look Y L c).h.obj X) ∧
    (Rays.sky U Y ρ).Lit p T ∧
    (∀ x, p ≤ x → ∃ K, Assembly Ω K (P.μ (ρ x)) fun m => (Rays.sky U Y ρ).map x (q m)) ∧
    ∀ m, m ≤ Ω → (Rays.sky U Y ρ).Relates (Rays.focus U Y L c) (q m) (P.μ (ρ 0) m) := by
  let := y.metal.integral.iMeasured
  let s := Rays.sky U Y ρ
  let l := Rays.dial u up r y d
  choose i pin using fun x hx => t _ (g.live (ok x hx)) (ok x hx)
  have src {p'} (ge : p ≤ p') : s.Lit p' ((U.look Y L c).h.obj X) := by
    apply lit_of_in
    intro x hx
    have ok : Y.metal.ok (Y.up.obj (P.row (ρ x)).src) := (Y.lift _).2
    exact ok.iso (Row.srcIso (i x (ge.trans hx)))
  have tgt {p'} (ge : p ≤ p') : s.Lit p' T := by
    apply lit_of_in
    intro x hx
    have ok : Y.metal.ok (Y.up.obj (P.row (ρ x)).tgt) := (Y.lift _).2
    exact ok.iso (Row.tgtIso (i x (ge.trans hx)))
  let j x (hx : p ≤ x) := asA ((view Y.metal).mapIso (Row.srcIso (i x hx)))
  let k x (hx : p ≤ x) := asA ((view Y.metal).mapIso (Row.tgtIso (i x hx)))
  have eq (x) (hx : p ≤ x) (m) :
      (j x hx).hom ≫ₐ l.z.map ((P.row _).cash m) = s.map x (q m) ≫ₐ (k x hx).hom := by
    have e := congrArg (view Y.metal).map ((i x hx).hom.comm m)
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e.symm
  refine ⟨src le_rfl, tgt le_rfl, ?_, ?_⟩
  · intro x hx
    obtain ⟨_,a⟩ := g.assembly (ok x hx)
    exact load a l.scales (j x hx) (k x hx) (eq x hx)
  · intro m hm
    refine ch m hm l _ (src left) (tgt left) fun x hx => ?_
    have h := left.trans hx
    refine ⟨ok x h, g.live (ok x h), j x h, k x h, ?_, eq x h m⟩
    have e := congrArg (view Y.metal).map (pin x h)
    erw [Functor.map_comp, Functor.map_comp] at e
    exact e

omit [CanvasLaw] [SkyAPI] [LengthComplete U.heart.C] [GeneralizedBooleanAlgebra M] in
theorem collect (t : ∀ w h, P.ok w → P.Through a d T q w h)
    {Z} {cash : M → (X ⟶ Z)}
    (e : (Row.mk X Z cash).map (U.look Y L c).h ≅ Row.mk _ T q)
    (eq : e.hom.src = 𝟙 ((U.look Y L c).h.obj X)) :
    ∀ p l, P.ok p → P.Reads d (Row.mk X Z cash) a p l := by
  intro p l ok
  obtain ⟨i,h⟩ := t p l ok
  refine ⟨Row.mapIso e (watch U Y p) ≪≫ i, ?_⟩
  change ((watch U Y p).map e.hom.src ≫ i.hom.src) ≫ _ = _
  erw [eq,CategoryTheory.Functor.map_id,Category.id_comp,h]

end Pod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
