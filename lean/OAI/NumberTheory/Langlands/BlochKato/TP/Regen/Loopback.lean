module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Dub
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spread

/-!
# Expense and loan through table readings

These results apply to an abstract X window at a high rectangular tableau.
We assume that the target operations respect representatives in that
window at scale 1, via corresponding raw operations.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Scale Studio Studio.Fabric Filter Local

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module A.Z.R X] [Module A.Z.R Y]

section
variable {I : ℕ → Type} (q : QBatch I)
  {s t u : HD I K} {s' u' : RowSeq I (Paint K)}

private abbrev flares (A : Aura K) (s' : RowSeq I (Paint K)) :=
  fun n i => A.flareW (mg n) (s' n i)

include h in
private lemma receipts (ds : A.Tableau s s') :
    Receipts (fun _ => A.E) (quilt (flares A s')) :=
  ds.quarto.mono fun _ q => h.ball_plate q

abbrev SlipGauge (A : Aura K) (s' : RowSeq I (Paint K)) :=
  Gauge (fun _ => A.E) (A.plate s')

abbrev Slip (gs : SlipGauge A s') (X : Type) [AddCommGroup X] [Module A.Z.R X] :=
  Window (gs.ball A.T) X

variable {gu : SlipGauge A u'} {gs : SlipGauge A s'}

/-- The window operation respects the raw one, at scale 1. -/
def Answers (hu : Draw u u') (hs : Draw s s')
    (W : Slip gu X) (W' : Slip gs Y)
    (f : (A.ink.F I).W u →ₗ[A.Z.R] (A.ink.F I).W s)
    (F : X →ₗ[A.Z.R] Y) : Prop :=
  ∀ v x, W.Rep 1 (h.readTable q hu v) x → W'.Rep 1 (h.readTable q hs (f v)) (F x)

private lemma records (hu : Draw u u') (hs : Draw s s')
    {W : Slip gu X} {W' : Slip gs Y}
    {f : (A.ink.F I).W u →ₗ[A.Z.R] (A.ink.F I).W s}
    {F : X →ₗ[A.Z.R] Y} (a : Answers h q hu hs W W' f F)
    {g : ∀ n, A.plates u' n →ₗ[A.E.R] A.plates s' n}
    (read : ∀ v, A.T.lin g (h.readTable q hu v) = h.readTable q hs (f v))
    {v x} (hv : W.Rep 1 v x) : W'.Rep 1 (A.T.lin g v) (F x) := by
  obtain ⟨w,rfl⟩ := (h.readTable q hu).surjective v
  rw [read]
  exact a w x hv

/-- If a window-map respects a fetch after increase in a critical rectangle,
then it has a modest cost (assuming total volume polynomial). -/
lemma loan_dip (pr : A.S.Primed) (ds : A.Tableau s s') (du : A.Tableau u u')
    {x p} (d : (A.hbed I).Drape x p s t) (r : (A.ink.F I).Readway s t (mark x p)) (ut : u ≤ t)
    (vol : POL' (fun n => ∑ᶠ i, Raw.vol A.P A.b (s' n i)))
    {W : Slip gu X} {W' : Slip gs Y}
    {F : X →ₗ[A.Z.R] Y}
    (a : Answers h q du.draw ds.draw W W' (dip (A.ink.F I) s t (mark x p) u) F) :
    Loan W W' F ((N.log ^ 4).exp) := by
  let := q.finite
  obtain ⟨C,c⟩ := h.ok
  refine fetch_coin (P := flares A u') (Q := flares A s') W W' _ F
    (records h q _ _ a (read_dip h q pr d r ut ds.draw (draw t) du.draw (draw p)))
    (c 1).one_le vol (receipts h du) (receipts h ds) ?_
  filter_upwards [rowDrape d ds.draw (draw t) (draw p), du.quarto,
    (du.draw.le (draw t)).mp ut, ae_cool] with n dr qu le hc i
  exact dip_fee h pr c (mg n) (dr i) (qu i) (le i) hc

end

variable {G : ℕ → Globe} {g : A.D.Gnomon G} (m : A.L.Meridian g)

private lemma change_paid (pr : A.S.Primed) (bal : g.Balanced A.dye)
    (x : ℕ) {C} (sane : A.dye.Sane C) :
    ∀ᶠ n in uf.f, ∀ s t p (e : paid s x n = t), A.bed.Drape x p s t →
      Expense A.E (A.flareW (mg n) s) (A.flareW (mg n) s)
        (dip (A.canvas (mg n)) s t (mark x p) t ∘ₗ sing h m x n e.le -
         gain n • LinearMap.id)
        (cool n ^ C * stain n)
        (C * Raw.vol A.P A.b s / cool n + echoChange n (Raw.vol A.P A.b t)) := by
  filter_upwards [sing_sharp h m x bal, ae_cool] with n hn hc s t p e d
  have qs := drape_quarto d
  have rd : (A.canvas (mg n)).Readway s t (mark x p) := (pr.loom _).toAligned.readway rfl d
  exact shake_coin A.E ((h.flare sane _).ballW qs)
    (fun v => (dip_same _).trans (rd.fetch_Wup v)) (hn _ _ e d.le qs)
    (dip_fee h pr sane _ d (qs.larger d.rect' d.le) le_rfl hc)

variable {I : Batch} (q : QBatch I)
  {s t : HD I K} {s' : RowSeq I (Paint K)}
  {gs : SlipGauge A s'}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma change_volume (hs : Draw s s')
    (c : POL' (fun n => Raw.vol A.P A.b (reps s n (I.first n)))) :
    POL' (fun n => Raw.vol A.P A.b (s' n (I.first n))) := by
  have eq : uf.cls (fun n => Raw.vol A.P A.b (reps s n (I.first n))) =
      uf.cls (fun n => Raw.vol A.P A.b (s' n (I.first n))) := by
    rw [uf.cls_eq]
    filter_upwards [hs.eventually] with n hn
    rw [hn]
  unfold POL'
  rw [← eq]
  exact c

/-- If the fetch-play and raw one-row projector are respected by
window operations, then fetch-play hits the projector image,
assuming critical rectangle and polynomial volume in the chosen row. -/
lemma turn (pr : A.S.Primed) (bal : g.Balanced A.dye)
    {x p} (d : (A.hbed I).Drape x p s t) (r : (A.ink.F I).Readway s t (mark x p))
    (e : s + (dime K x).charge I = t) (hs : Draw s s')
    (cs : POL' (fun n => Raw.vol A.P A.b (reps s n (I.first n))))
    (ct : POL' (fun n => Raw.vol A.P A.b (reps t n (I.first n))))
    (W : Slip gs X) {F E : Module.End A.Z.R X}
    (af : Answers h q hs hs W W (dip (A.ink.F I) s t (mark x p) t ∘ₗ resing h m x e.le) F)
    (ae : Answers h q hs hs W W (listen h s) E) (v : X) :
    ∃ u, F u = E v := by
  obtain ⟨C,c⟩ := h.ok
  obtain ⟨t',ht,e'⟩ : ∃ t', Draw t t' ∧ ∀ n i, paid (s' n i) x n = t' n i :=
    ⟨_, e ▸ hs.add ((dime K x).draw I), fun _ _ => rfl⟩
  let b n i := dip (A.canvas (mg n)) (s' n i) (t' n i) (mark x (reps p n i)) (t' n i)
  let a n i := sing h m x n (e' n i).le
  refine turn_coin (P := flares A s') W (fun n i => b n i ∘ₗ a n i) I.first F E
    (records h q hs hs af ?_)
    (records h q hs hs ae (read_pick h q hs))
    C (change_volume hs cs) (change_volume ht ct) (receipts h (tableau_s d hs)) ?_ v
  · intro u
    change A.T.flock (fun n i => b n i ∘ₗ a n i) _ = _
    rw [A.T.flock_comp,LinearMap.comp_apply,read_sing h m x q e.le hs ht]
    exact read_dip h q pr d r le_rfl hs ht ht (draw p) _
  · filter_upwards [change_paid h m pr bal x c, rowDrape d hs ht (draw p)]
      with n hn dr
    exact hn _ _ _ (e' _ _) (dr _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
