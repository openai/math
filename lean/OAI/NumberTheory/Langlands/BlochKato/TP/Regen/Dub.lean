module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Stylus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Coins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Dime
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spark
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense.ExpenseMore

/-!
# Reading the feedback

Transfer the feedback expense through the flare. On a batch of rows
during tableau reading, a stroke still reads as the original ordinary
operations, and a one-row projector still as the one-row projector.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Filter Studio Scale Fabric Local

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (A : Aura K)



private lemma mist_to_flare {m : ℕ} [NeZero m] {s t : Paint K}
    {f : Module.End A.E.R (A.fixed.M (Coef.pair m))}
    {g : (A.canvas m).W s →ₗ[A.E.R] (A.canvas m).W t}
    (comm : ∀ v (w : (A.canvas m).W s), A.eta _ v = w.val → A.eta _ (f v) = (g w).val)
    {B c} (pay : Expense A.E (A.mist m s) (A.mist m t) f B c) :
    Expense A.E (A.flareW m s) (A.flareW m t) g B c := by
  refine Expense.of_force pay.one_le pay.nonneg fun r hr w hw => ?_
  obtain ⟨u,hu,e⟩ := hw
  let v := A.L.ink _ u
  refine (pay.force hr (x := v) ⟨u,hu,rfl⟩).imp fun a ha => ?_
  have e' : A.eta _ (a • v) = (a • w).val := by
    rw [A.E.equivar_linearMap, show A.eta _ v = w.val from e]
    exact (A.E.equivar_linearMap ((A.canvas m).W s).subtype a w).symm
  change (g (a • w)).val ∈ A.flare m t _
  rw [←comm _ _ e']
  exact (A.mem_flare ..).mpr ha

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)

variable {I : ℕ → Type} {s t : HD I K} {s' t' : RowSeq I (Paint K)}

private lemma discrepancy {R V W : Type} [Ring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (η : V →ₗ[R] W)
    {X Y : Submodule R W} {f : Module.End R V} {g : X →ₗ[R] Y}
    (h : ∀ v (w : X), η v = w.val → η (f v) = (g w).val)
    (z : ℤ) (u : X ≤ Y)
    (v) (w : X) (e : η v = w.val) :
    η ((f-z • 1) v) = ((g-z • Submodule.inclusion u) w).val := by
  simp [h v w e, e]

section Stroke
variable {G : ℕ → Globe} {g : A.D.Gnomon G} (p : A.L.Meridian g) (x : ℕ)

def sing (n) {s t : Paint K} (e : paid s x n ≤ t) :
    (A.canvas (mg n)).W s →ₗ[A.E.R] (A.canvas (mg n)).W t :=
  ((stroke p x dark).carriesBase h.ink_ok n).Wmap e

def resing (e : s + (dime K x).charge I ≤ t) :
    (A.ink.F I).W s →ₗ[A.Z.R] (A.ink.F I).W t :=
  ((stroke p x dark).carriesRaw I h.ink_ok).Wmap e

lemma sing_eta (n) {s t : Paint K} (e : paid s x n ≤ t) (v) (w : (A.canvas (mg n)).W s)
    (ew : A.eta _ v = w.val) :
    A.eta _ (play p x (Coef.pair (mg n)) n v) = (sing h p x n e w).val := by
  let f := play p x (Coef.pair (mg n)) n
  exact (Lens.map_eta f v).symm.trans (congrArg (Lens.map f).f ew)

lemma sing_sharp (bal : g.Balanced A.dye) :
    ∀ᶠ n in uf.f, ∀ s t (e : paid s x n = t) (st : s ≤ t), Quarto A.P A.b s →
      Expense A.E (A.flareW (mg n) s) (A.flareW (mg n) t)
        (sing h p x n e.le - gain n • (A.canvas (mg n)).Wup st)
        (stain n) (echoChange n (Raw.vol A.P A.b t)) := by
  filter_upwards [play_sharp h p bal x] with n pay s t e st qs
  specialize pay (mg n) s qs
  rw [e] at pay
  refine mist_to_flare A ?_ pay
  exact discrepancy _ (sing_eta h p x n e.le) (gain n) ((A.canvas (mg n)).W_mono st)

lemma read_sing (q : QBatch I) (e : s + (dime K x).charge I ≤ t)
    (hs : Draw s s') (ht : Draw t t') (e' : ∀ n i, paid (s' n i) x n ≤ t' n i)
    (v : (A.ink.F I).W s) :
    A.T.flock (fun n i => sing h p x n (e' n i)) (h.readTable q hs v) =
      h.readTable q ht (resing h p x e v) := by
  let pen := line p x dark
  let F := (A.ink.migrate I).f
  let w := resing h p x e v
  have r := h.readTable_ambient q ht w
  rw [show F w.val = _ from A.ink.stroke_migrate I pen v.val] at r
  refine A.T.flock_eq _ ?_
  filter_upwards [h.readTable_ambient q hs v, r,
      A.T.rep_dcMap (fun n (_ : I n) => A.ink.strokeBase pen n) (F v.val)]
    with ω a b c i
  apply Subtype.ext
  exact (congrArg (A.ink.strokeBase pen _).f (a i)).trans ((b i).trans (c i)).symm

end Stroke

variable {J : Batch}

def listen (s : HD J K) : Module.End A.Z.R ((A.ink.F J).W s) :=
  ((A.ink.spin J h.ink_ok).acts_all J.e (fun _ => .e)).Wmap (add_zero s).le

lemma read_pick {s : HD J K} {s'} (q : QBatch J) (hs : Draw s s')
    (v : (A.ink.F J).W s) :
    A.T.lin (fun n => pick (J.first n)) (h.readTable q hs v) =
      h.readTable q hs (listen h s v) := by
  let F := (A.ink.migrate J).f
  let w := listen h s v
  have r := h.readTable_ambient q hs w
  rw [show F w.val = _ from A.ink.migrate_spin J h.ink_ok J.e v.val] at r
  apply A.T.lanes_ext
  filter_upwards [A.T.rep_lin (fun n => pick (J.first n)) (h.readTable q hs v),
      h.readTable_ambient q hs v, r,
      A.T.rep_spin_diag J A.ink.base J.e _ J.e_val (F v.val)]
    with ω e a b c i
  rw [e,pick_apply]
  refine Subtype.ext (Eq.trans ?_ ((b i).trans (c i)).symm)
  split
  · simpa using a i
  · simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
