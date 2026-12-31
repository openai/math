module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Mounted

/-!
# Tuning on horizontal lag trajectories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open FundamentalCurve LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {p : Nat.Primes}

variable {k : Fieldkit B} {d : Place.Actual k.bg p}
variable {t : Timbral d} {F : WireSys B.R.N}
variable {J : Type} [Finite J]
variable (c : Tuner L p F d.R d.emb)
variable {I : Type} (U : UFrame I) (n : I → Mark p)

local notation "P" => L.prod (Option J)

def WideAfter (σ : I → (P).Spec F) : Prop :=
  ∀ price : (P).Spec F → ℝ, ∀ᶠ i in U.f, price (σ i) ≤ (n i).w

def Tuner.ingest (σ : (P).Spec F) : Pickup d.toPodium P :=
  fun x => c.adapt (σ.sp x)

omit [Serre.Available] [Brew] [Blend]

variable {U n}

theorem Tuner.sepDist {ls : I → J → ℤ} [RankQuotients.{0}] [T.SecantLaws]
    {σ : I → (P).Spec F}
    (lag : ∀ i, c.track.Lags 1 (ls i) (σ i))
    (esc : Lags.Escapes U ls) (wide : WideAfter U n σ) {X} (x y : (P).pred X) :
    Tendsto (fun i => dist
      ((c.ring (n i).w.property).sp ((σ i).sp x))
      ((c.ring (n i).w.property).sp ((σ i).sp y))) U.f (𝓝 (dist x y)) := by
  let fee (s : (P).Spec F) (w : {x : ℝ // 0 < x}) :=
    dist ((c.ring w.property).sp (s.sp x)) ((c.ring w.property).sp (s.sp y))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have step (s : (P).Spec F) : ∃ b : ℝ, ∀ w : {x : ℝ // 0 < x}, b ≤ w →
      dist (fee s w) (dist (s.sp x) (s.sp y)) < ε/2 := by
    let : Nonempty {x : ℝ // 0 < x} := ⟨⟨1,one_pos⟩⟩
    have top : Tendsto (fun w : {x : ℝ // 0 < x} => w.val) atTop atTop := by
      refine tendsto_atTop.2 fun u => Filter.eventually_atTop.2 ?_
      exact ⟨⟨max 1 u, one_pos.trans_le (le_max_left _ _)⟩,
        fun _ h => (le_max_right _ _).trans h⟩
    have h := c.ring_limit (fun w => w.property) top (s.sp x) (s.sp y)
    obtain ⟨b,hb⟩ := Filter.eventually_atTop.1
      (Metric.tendsto_nhds.1 h (ε/2) (half_pos hε))
    exact ⟨b,hb⟩
  choose price hz using step
  filter_upwards [wide price,
    Metric.tendsto_nhds.1 (c.track.dist_lags esc lag x y) (ε/2) (half_pos hε)] with i hi h
  exact (dist_triangle ..).trans_lt ((add_lt_add (hz _ (n i).w hi) h).trans_eq
    (add_halves _))

variable {K : Type} [Finite K]
local notation "H" => L.prod (Option K)
variable {add : (L.prod (Option K)).Emb (L.prod (Option J))}
variable {res : (L.prod (Option J)).Spec (L.prod (Option K))}
variable {ls : I → J → ℤ} {ws : I → K → ℤ}
variable {σ : I → (L.prod (Option K)).Spec F}

/-- Handles both id and the thin parent pickup pulled to child. -/
theorem Tuner.tuned_lag [RankQuotients.{0}] [T.SecantLaws]
    (lag : ∀ i, c.track.Lags 1 (ws i) (σ i))
    (esc : Lags.Escapes U ws) (wide : WideAfter U n σ)
    (back : ∀ {X} (x : (H).pred X), res.sp (add x) = x) :
    Tuned (d := d) (G := P) U n (fun i => c.ingest ((σ i).comp res)) add where
  spec := EvSpec.all _ (fun i => c.adapt.spec.comp ((σ i).comp res))
  dist x y := by
    change Tendsto (fun i => dist
      ((c.ring (n i).w.property).sp ((σ i).sp (res.sp (add x))))
      ((c.ring (n i).w.property).sp ((σ i).sp (res.sp (add y))))) _ _
    rw [back, back]
    exact c.sepDist lag esc wide x y

omit [Finite J] in
private theorem turn_eq (l : J → ℤ) (j : Option J) :
    c.track.turn 1 l j = c.track.F ^ j.elim 0 l := by
  cases j <;> simp [Recording.turn]

theorem Tuner.hits_lag {y : J} (merge : Option J → Option K)
    (map : ∀ j {X} (x : L.unary.pred X), res.sp (L.axis j x) = L.axis (merge j) x)
    (lag : ∀ i, c.track.Lags 1 (ws i) (σ i))
    (off : ∀ᶠ i in U.f, ∀ j, j ≠ some y →
      j.elim 0 (ls i) = (merge j).elim 0 (ws i))
    (pt : ∀ᶠ i in U.f, (n i).z.1.1 = Cyc.base p ((merge (some y)).elim 0 (ws i))) :
    Hits c y U n ls (fun i => c.ingest ((σ i).comp res)) where
  quiet j hj _ x := by
    filter_upwards [off] with i hi
    show c.adapt ((σ i).sp (res.sp (L.axis j x))) = _
    rw [map, lag, turn_eq c (ws i), turn_eq c (ls i), hi j hj]
  loud x := by
    filter_upwards [pt] with i hi
    show c.adapt ((σ i).sp (res.sp (L.axis _ x))) = _
    have : (n i).z.1 = ⟨_,Cyc.good_base p ((merge (some y)).elim 0 (ws i))⟩ :=
      Subtype.ext hi
    rw [this, c.track.sample, map, lag, turn_eq c (ws i)]

theorem Tuner.separation_lag (back : ∀ {X} (x : (H).pred X), res.sp (add x) = x)
    (n : Mark p) (σ : (H).Spec F) {X} (x : (P).pred X) :
    separation (d := d) (G := P) n (c.ingest (σ.comp res)) x (add (res.sp x)) = 0 := by
  change dist ((c.ring n.w.property).sp (σ.sp (res.sp x)))
    ((c.ring n.w.property).sp (σ.sp (res.sp (add (res.sp x))))) = _
  rw [back, dist_self]

variable [QLinear k.bg.N]
variable {S : Store.{0}} {W : ChartBook S} {M : PackOn W B.R.N}
variable {A AH : Stock B.R.N.op S}
variable (g : Console M.op (L.prod (Option J)).op A)
variable (n : Mark p) (knob : d.R.door.Knob d.emb M) (firm : knob.Firm)

include firm

theorem Tuner.output_ingest_shut
    (σ : (P).Spec F) {X} (u) (x : (P).pred (M.bat u ⊗ₒ X)) :
    output d.toPodium n.w c.full knob g (c.ingest σ) (shut g u x) =
      gird _ _ ((Day d.emb n.w.property).toOp X ((knob.amp n.w.property).close u
        ((lower d.R d.emb n.w.property).sp (c.touch.sp (σ.sp x))))) := by
  rw [output_eq_answer d.toPodium _ _ _ g (c.ingest σ) firm (c.touch.comp σ)
    (fun _ => rfl)]
  congr 1
  have h := answer_shut knob g (c.touch.comp σ) n.w.property u x
  exact (((Day d.emb n.w.property).toOp X).apply_symm_apply _).symm.trans
    (congrArg ((Day d.emb n.w.property).toOp X) h)

theorem Tuner.output_ingest_extension
    (j : Console M.op (H).op AH) (σ : (H).Spec F)
    (back : ∀ {X} (x : (H).pred X), res.sp (add x) = x)
    {X} (x : AH.sys.pred X) :
    output d.toPodium n.w c.full knob g (c.ingest (σ.comp res)) (extension add g j x) =
      output d.toPodium n.w c.full knob j (c.ingest σ) x := by
  obtain ⟨u,x,rfl⟩ := (eventually_shut j (X := X.unop) x).exists
  erw [extension_shut, c.output_ingest_shut g n knob firm, c.output_ingest_shut j n knob firm]
  have : (σ.comp res).sp (add x) = σ.sp x := congrArg σ.sp (back x)
  erw [this]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
