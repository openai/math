module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Clear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APIFly

/-! Project tests onto the inputs to Rain. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Analysis.Langlands

open Studio Gait Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {J : Type}
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (S : Finset (Place ℚ))

open Scale
variable {epochIndex : Unit} [epoch : Epoch epochIndex]

lemma batch_poly : POL' (fun n => (Nat.card (Fin (n+1)):ℝ)) := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact moderate_self.add moderate_one

def batch : Batch where
  idx n := Fin (n+1)
  first _ := 0
  small := by
    simpa only [Nat.card_eq_fintype_card] using POL.qp batch_poly

lemma noise_qp : QP' (fun n => noise B (depth n)) := by
  simp only [noise,pad,lever,depth,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have x := ((qp_std ((B.loudness:ℝ)^2)).mul
      ((((qp_N.add qp_one).pow 30).pow 4).pow B.loudness)).pow 4
  exact x

lemma glimpse {E : Point} (U : Zoom E)
    {X Y : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]
    [∀ n, MulAction E.M (Y n)] [∀ n, Nonempty (Y n)]
    (x : U.Obj (fun n => batch n → X n))
    (f : ∀ n, X n → Y n) (hf : ∀ n, E.Equivar (f n)) :
    ∃ y : U.Obj (fun n => batch n → Y n),
      ∀ᶠ ω in U.env, ∀ i, U.rep y ω i = f _ (U.rep x ω i) := by
  refine ⟨U.map (fun n p i => f n (p i)) x, ?_⟩
  refine Eventually.mono (U.rep_map (f := fun n p (i : batch n) => f n (p i)) ?_ x) (fun _ e i => congrFun e i)
  exact Eventually.of_forall fun n a p => funext fun i => hf n a (p i)

lemma caught {d : Desk K} {n x : ℕ} {z : Screen d B T J} {j : J}
    {g : Form D T (d.sun x (reachN n))}
    (dark : dark d B T x z)
    (err : Within B T (noise B (depth n))
      (diff B T (pitch n) (lamp d B T x (reachN n) z j) g)) :
    let lane := fun k => z x k j
    d.Blind B T x lane ∧
      (B.bass _).lat T g -
        (2 ^ Amp.beat n : ℕ) • d.crop B T x (reachN n) lane ∈
        (B.cloud T _).ball (noise B (depth n)).toNNReal := by
  refine ⟨dark j,?_⟩
  rw [← neg_sub]
  exact (B.cloud T _).neg err


variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype J] (rad : Echo.Radar K J)

namespace Trip

def Gate (t : Trip K) (e : Seam K) (n : ℕ) : Prop :=
  ∀ (gx : J → Form D T (t.Xt (depth n))) (gy : J → Form D T (t.Yt (depth n))),
    (∀ᶠ σ in T.env,
      Peel.Wet rad D dye t.d.v t.x t.y n t.h e (dg n)
        (fun j => send D T (dg n) (gx j) σ)
        (fun j => send D T (dg n) (gy j) σ)) →
    t.License B T n gx gy

variable {B T S rad}
  {t : Trip K} {A} {U : Zoom T.target}

lemma Tower.clear (w : t.Tower B T S rad A)
    (sky : Skies B T S)
    (rain : t.d.Rain B T U batch rad)
    {e : Seam K} (post : Postcard e)
    (gt : ∀ᶠ n in atTop, t.Gate B T rad e n) :
    w.Clear sky U := by
  intro b p rows
  let C := t.d.concerto B T rad
  obtain ⟨z,zrep⟩ :=
    glimpse (Y := fun _ => C.Score) U p (fun _ u => u.1) (fun _ _ _ => rfl)
  choose gx xrep using fun j : J =>
    glimpse (Y := fun n => Form D T (t.d.sun t.x (reachN n))) U p
      (fun _ u => u.2.1 j) (fun _ _ _ => rfl)
  choose gy yrep using fun j : J =>
    glimpse (Y := fun n => Form D T (t.d.sun t.y (reachN n))) U p
      (fun _ u => u.2.2 j) (fun _ _ _ => rfl)
  have zg : ∀ᶠ ω in U.env, ∀ i, U.rep z ω i ∈ C.Ball A (tests 0.06) b := by
    filter_upwards [rows,zrep] with ω r ez i
    rw [ez]
    exact (w.ball b).subset (r i).1.safe.1
  have ex := eventually_all.mpr xrep
  have ey := eventually_all.mpr yrep
  have cx : t.d.Catching B T U batch rad z t.x gx (fun n => noise B (depth n)) := by
    filter_upwards [rows,zrep,ex] with ω r ez eg
    dsimp only
    intro i j
    erw [ez, eg]
    exact caught B T (r i).1.safe.2.1 ((r i).2.2 j).1.1
  have cy : t.d.Catching B T U batch rad z t.y gy (fun n => noise B (depth n)) := by
    filter_upwards [rows,zrep,ey] with ω r ez eg
    dsimp only
    intro i j
    erw [ez, eg]
    exact caught B T (r i).1.safe.2.2 ((r i).2.2 j).2.1
  have wet := rain w.vld.ne A w.x w.y t.h e post batch_poly z b zg gx gy _ (noise_qp B) cx cy
  have lift : ∀ᶠ ω in U.env, t.Gate B T rad e (U.idx ω) :=
    show _ ∈ Filter.map U.idx U.env by
      rw [U.projection]
      exact epoch.le gt
  filter_upwards [wet,lift,ex,ey] with ω h g ax ay i
  refine g _ _ ?_
  have xeq := funext fun j => ax j i
  have yeq := funext fun j => ay j i
  erw [←xeq, ←yeq]
  exact h i

end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
