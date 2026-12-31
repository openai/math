module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Resolve

/-! Batch argument. Amplify row costs for a bounded observable set. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

open Studio Filter

variable {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)

namespace Trip

variable (t : Trip K)

structure Watch (J X : Type) [MulAction T.target.M X] where
  safe : Set X
  eye (i l : ℕ) : X → J → B.Plot T (t.top i l)
  act (a : T.target.M) (i l z j) : eye i l (a • z) j = a • eye i l z j
  stable : T.target.Stable safe
  pull ⦃z⦄ : z ∈ safe → ∀ i {h l}, h ≤ l → ∀ j,
    (t.pref i l h).clip B T (eye i l z j) = eye i h z j

variable {t B T} {J X : Type} [MulAction T.target.M X]

namespace Watch

variable (W : t.Watch B T J X)

def center (z) (j) :=
  t.port.clip B T (W.eye t.x t.h z j)

lemma center_act (a : T.target.M) (z j) :
    W.center (a • z) j = a • W.center z j := by
  rw [center, center, W.act, act_map]

def Small (z) :=
  ∀ j, Within B T (t.r/t.s) (t.slit.clip B T (W.center z j))

structure Ready (z : X) : Prop where
  safe : z ∈ W.safe
  crude (j) : Within B T t.R (W.center z j)
  pay (k) : 1 ≤ k → ∀ j, Within B T (t.a*t.r*gust k) (W.eye t.y k z j)


variable {W} in
lemma Small.act {z} (h : W.Small z) (a : T.target.M) :
    W.Small (a • z) := fun j => by
  rw [W.center_act, act_map]
  exact (h j).act _

variable {W} in
lemma Ready.act {z} (h : W.Ready z) (a : T.target.M) :
    W.Ready (a • z) where
  safe := W.stable a h.safe
  crude j := by rw [W.center_act]; exact (h.crude j).act _
  pay k hk j := by rw [W.act]; exact (h.pay k hk j).act _

abbrev Pack (_ : t.Watch B T J X) (n : ℕ) :=
  X × (J → Form D T (t.Xt (depth n))) × (J → Form D T (t.Yt (depth n)))

def test (n : ℕ) : Set (W.Pack n) :=
  {p | W.Ready p.1 ∧ W.Small p.1 ∧ ∀ j,
    t.Guard B T (pitch n) (W.eye t.x (depth n) p.1 j)
      (W.eye t.y (depth n) p.1 j) (p.2.1 j) (p.2.2 j)}

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {κ : ℕ → Cardinal.{0}} (U : Scale.Transfer (fun _ => T.target) κ) (I : ℕ → Type)

variable [Nonempty X] in
def Permit : Prop :=
  ∀ p : U.Obj (fun n => I n → W.Pack n),
    Amp.Rows U W.test p →
    Amp.Rows U (fun n => {u | t.License B T n u.2.1 u.2.2}) p

variable [Fintype J]
  (ok : B.Endorsed T) (vld : t.Valid D.b)

include ok vld

open Scale (uf)


omit [Fintype J] in
lemma safe_test : ∀ᶠ n in uf.f, T.target.Stable (W.test n) := by
  apply epoch.le
  filter_upwards [depth_top.eventually (vld.space D.pos B.loudness)] with n s
  rintro a p ⟨h,k,b⟩
  refine ⟨h.act a,k.act a,fun j => ?_⟩
  rw [Prod.smul_fst,W.act,W.act]
  exact (b j).act ok vld s a

lemma reach {z} (h : W.Ready z) (k : W.Small z) :
    ∀ᶠ n in uf.f, T.target.Force (toll (Fintype.card J) (depth n)) (fun a =>
      a • z ∈ Prod.fst '' W.test n) := by
  apply epoch.le
  filter_upwards [depth_top.eventually (vld.space D.pos B.loudness)] with n s
  refine (launch ok vld s (pitch n) (W.eye t.x _ z) (W.eye t.y _ z)).imp fun a w => ?_
  choose gx gy b using w
  refine ⟨(a • z,gx,gy), ⟨h.act a, k.act a, fun j => ?_⟩, rfl⟩
  simp only [W.act]
  exact b j

def Goal (z) :=
  ∀ j, Within B T (t.estimate B.loudness) (W.center z j)


variable (sane : dye.OK)
include sane

lemma finish {n} (hi : t.Height B.loudness n)
    (p : W.Pack n) (b : p ∈ W.test n) (l : t.License B T n p.2.1 p.2.2) :
    T.target.Force (Fintype.card J * t.levy D.b) (fun a => W.Goal (a • p.1)) := by
  obtain ⟨r,k,b⟩ := b
  have c (j) : t.captain B T (W.eye t.x (depth n) p.1 j) = W.center p.1 j := by
    rw [captain,W.pull r.safe t.x hi.le]; rfl
  have chk (j) :
      t.Check B T n (W.eye t.x _ p.1 j) (W.eye t.y _ p.1 j) (p.2.1 j) (p.2.2 j) := by
    refine ⟨?_,?_,fun i => ?_, b j⟩
    · rw [c]; exact r.crude j
    · rw [c]; exact k j
    · rw [W.pull r.safe _ i.isLt]
      exact r.pay _ (by omega) _
  exact (row ok sane vld hi chk l).imp fun a w j => by
    rw [W.center_act, ←c]; exact w j

variable {U I} [Nonempty X] [∀ n, Finite (I n)]
  (size : ∀ᶠ n in uf.f, n+1 ≤ Nat.card (I n))
  (permit : W.Permit U I)

include size permit

lemma cruise {z} (h : W.Ready z) (k : W.Small z) :
    T.target.Force (Fintype.card J * t.levy D.b) (fun a => W.Goal (a • z)) := by
  have low := ((toll_small (Fintype.card J)).comp depth_top).mono_left epoch.le
  refine stow U I z W.Goal _ (mul_nonneg (by positivity) (levy_nonneg D t))
    (fun _ => Prod.fst) (fun _ _ _ => rfl) W.test (W.safe_test ok vld) _
    low (W.reach ok vld h k) size ?_
  intro p b
  have hi : ∀ᶠ ω in U.env, t.Height B.loudness (U.idx ω) :=
    show _ ∈ Filter.map U.idx U.env by
      rw [U.projection]
      exact epoch.le (vld.height (loud B))
  filter_upwards [hi,b,permit p b] with ω h b l i
  exact W.finish ok vld sane h _ (b i) (l i)

lemma fly {z} (h : W.Ready z) :
    T.target.Force (t.due D.b (Fintype.card J) B.loudness)
      (fun a => W.Goal (a • z)) := by
  have pre :
      T.target.Force
        (Fintype.card J * (boxVol D.b t.fin *
          (slitBase B.loudness t.s + 2*Real.log (t.R/t.r))))
        (fun a => W.Small (a • z)) := by
    apply pay_many
    intro j
    obtain ⟨_,_,_,q⟩ := vld.slit
    have cut := ok.cut_bound q le_rfl
    have s := pay_slit vld.unit vld.r0 vld.le (capacity_nonneg D.pos t.fin)
      cut (ok.rank _).le (h.crude j)
    exact s.imp fun a b => by rw [W.center_act]; exact b
  rw [due,fare, ←vld.cap D.pos]
  refine pre.bind fun a k => ?_
  exact (W.cruise ok vld sane size permit (h.act a) k).imp fun b w => by
    rw [mul_smul]; exact w

end Watch

end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
