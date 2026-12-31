module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sounding
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ledger
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sea
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Weaving
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated.Retell
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Pier.Fairway
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Meter.Push

/-! Assemble loom from local Reel data, via Ward crests. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var _root_.MeasureTheory ArithmeticIntersections Arith
open scoped Ac

variable [Division] [TorsionData] [Code.Phases] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [U.CI]
    {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] {X : Clear U R}

variable (s : Studio M (amber U R X)) (l : Ledger Λ (amber U R X)) (τ : Λ → Gram.Triple)
  (p : Pigment (Raw U R))
  (c : Compass (amber U R X)) (y : Yaw (amber U R X))

def Warp (w : Tree) : Prop :=
  ∃ (G : Ac.{0}) (_ : Abel G) (_ : Measured G)
    (S : Atelier G (Ticket M w)) (A : Diagram w.channel G)
    (F : Cloth S A) (_ : F.Still) (g : AF G (Clear U R))
    (i : Lens g (A 0) (w.eval X))
    (Ω : Type) (_ : MeasurableSpace Ω)
    (r : Reel F Ω) (row : Ω → Record Λ w.pos),
    TightAF g ∧ Equipped F s p c y (i.seq (amberLens X w)) ∧
      r.Valid ∧ Measurable row ∧ r.Flush τ row ∧
        ∀ E, MeasurableSet E →
          (i.seq (amberLens X w)).cut (r.m.cell (row ⁻¹' E) 0) = (l.meter w .one).cell E

private def rootHom {w : Tree} {G D : Ac.{0}} [Abel G] [Measured G] [Abel D] [Measured D]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    (F : Cloth S A) [F.Still] {Y : D}
    {g : AF G D} (hg : TightAF g) (i : Lens g (A 0) Y) :
    RankHom F.Pool (Sb Y) where
  toFun K := i.cut (K 0)
  map_bot' := i.cut_bot
  map_top' := i.cut_top
  map_sup' _ _ := i.cut_sup hg.exact _ _
  map_inf' _ _ := i.cut_inf hg.exact _ _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' K := (hg.cut_rk _ _).trans ((K.rk_at _).trans (one_mul _).symm)

variable {s l τ p c y} [Finite Λ]

omit [Division] [TorsionData] [Code.Phases] [U.CI] in
lemma amber_tight :
    TightAF (amber U R).toAF :=
  ⟨amber_exact U R,fun _ => rfl⟩

private theorem windUp {w : Tree} (k : Warp s l τ p c y w) (hτ : Measurable τ) :
    ∃ n n', Row (w := w) (Λ := Λ) s p c y n ∧
      Ward.Flush τ n.measure ∧ Sounding s y n' ∧
      (∀ E, n'.cell E = (amberLens X w).cut (n.cell E)) ∧
      (∀ E, MeasurableSet E →
        n'.cell (Prod.fst ⁻¹' E) = (l.meter w .one).cell E) := by
  obtain ⟨G,_,_,S,A,F,_,g,i,Ω,_,r,row,hg,hf,hr,hm,cash,eq⟩ := k
  let m := r.m.map (hr.decode row) (hr.decode_meas hm)
  refine ⟨m.push (rootHom F hg i),
    m.push (rootHom F (hg.seq amber_tight) (i.seq (amberLens X w))),
    ⟨G,inferInstance,inferInstance,S,A,F,inferInstance,g,i,m,hg,hf,?_,fun _ => rfl⟩,?_,?_,?_,?_⟩
  · intro b x q
    rw [show m.measure = r.m.measure.map (hr.decode row) from Meter.measure_map _ _ _]
    refine (hr.aim _ _).map (hr.decode_meas hm) (measurable_const.mul (Ward.meas ..)) ?_ ?_
    · intro ω
      rw [map_smul, Rat.smul_def]
      rfl
    · intro E hE; dsimp only [m]; rw [Meter.cell_map _ hE]
  · rw [Meter.measure_push, show (rootHom F hg i).scale = 1 from rfl,
      ENNReal.ofReal_one, one_smul]
    exact Ward.flush_of hτ ⟨hr.decode_meas hm,(Meter.measure_map _ _ _).symm⟩ cash
  · refine sounding hr row hf.toIllustration hf.pitch _ (fun E hE => ?_)
    dsimp only [m]
    rw [Meter.cell_push,Meter.cell_map _ hE]
    rfl
  · intro E
    exact Lens.cut_seq i _ amber_tight.exact _
  intro E hE
  dsimp only [m]
  rw [Meter.cell_push, Meter.cell_map _ (measurable_fst hE)]
  exact eq E hE

omit [Division] [TorsionData] [Code.Phases] [Serre.Available.{0}] in
private theorem iso1 {C : Ac} {X Y : C} (i : IsoA X Y) :
    (Col.one.iso i).hom = i.hom := by
  have h := (Col.one.pack X).inc_map (Col.one.pack Y) i.hom ()
  change aid _ ≫ₐ (Col.one.iso i).hom = _ ≫ₐ aid _ at h
  rwa [Mor.aid_seq,Mor.seq_aid] at h

omit [Division] [TorsionData] [Code.Phases] [Serre.Available.{0}] in
private theorem af1 {C D : Ac} (F : AF C D) (X : C) :
    (Col.one.af F X).inv = aid (F X) := by
  have h := ((Col.one.pack X).af F).inc_map (Col.one.pack (F X)) (aid _) ()
  change F.map (aid _) ≫ₐ (Col.one.af F X).inv = _ ≫ₐ aid _ at h
  simpa using h

omit [Finite Λ] [Division] [TorsionData] [Code.Phases] [Serre.Available.{0}] in
private theorem mp {w v : Tree} (e : v.pos → w.pos) :
    Measurable (LeafBox.sub (Λ := Λ) e) :=
  (Measurable.of_eval (fun _ => (measurable_pi_apply _).comp measurable_fst)).prodMk
    (Measurable.of_eval (fun _ => (measurable_pi_apply _).comp measurable_snd))

theorem loom_of_warp
    (k : ∀ w, Warp s l τ p c y w) (hτ : Measurable τ)
    (hs : s.Valid) (hl : l.Valid s) (hc : c.Steady) (hy : y.Coherent) :
    ∃ a : Atlas M Λ X, Loom s p c y a := by
  choose n m row cash sound clear eq using fun w => windUp (k w) hτ
  let b : Atlas M Λ (amber U R X) := ⟨m⟩
  refine ⟨⟨n⟩,Atlas.Coherent.woven ?_,⟨τ,hτ,cash⟩,hc,row⟩
  refine Atlas.Coherent.of_cells (b := b)
    ⟨amber_tight.exact, fun _ => (one_mul _).symm, zero_le_one⟩ _ ?_ clear
  refine Pier.coherence hs hy b sound ?_ ?_
  · intro w v e E hE
    change (m v).cell (Prod.fst ⁻¹' (LeafBox.sub e ⁻¹' E)) = Mor.push _ ((m w).cell _)
    rw [eq _ _ (mp _ hE), eq _ _ hE, hl.reindex _ _ hE, iso1]
  · intro w v E hE
    change (m (w.pair v)).cell (Prod.fst ⁻¹' (LeafBox.sub Sum.inl ⁻¹' E)) =
      (tRight (v.eval (amber U R X))).sub ((m w).cell _)
    rw [eq _ _ (mp _ hE), eq _ _ hE, hl.cylinder _ _ hE, Studio.cyl, af1,Sb.tensor_top]
    exact Mor.aid_push _

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
