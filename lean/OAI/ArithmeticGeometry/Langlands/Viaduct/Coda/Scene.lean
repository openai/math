module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Sleeve
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Completion
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.Meter.Read
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Coupler
import OAI.NumberTheory.Langlands.Port.Joint
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Panels

In any configuration of pairwise apart row and column slots ("scene"),
obtain a panel label realizing the array law on the associated cells.
These are compatible upon taking subscenes along ports.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic

open MeasureTheory Function Port
open scoped Ac
open Badge

variable {W : Ac.{0}} [Tensor W] {B : WireSys W} {X Y D : W} {p : Button B}
variable {α β σ τ : Type}

/-- Hypotheses on the edge and array for reading panels. -/
structure Story (p : Button B) where
  packs : Packs B.mass
  r : Word → ℝ
  μ : Measure Pattern
  law : ArrayLaw r μ
  presents : Presents r p

/-- A family of row and column slots. -/
structure Scene (p : Button B) (X : W) (α β : Type) where
  mass : B.mass X = 1
  r : Sleeve (fun _ : α => p.R) X
  c : Sleeve (fun _ : β => p.C) X
  apart i k : (r.p i).Apart (c.p k)

namespace Scene

variable (s : Scene p X α β) (t : Scene p Y σ τ) (u : Story p)

def sub (f : σ → α) (g : τ → β) (a : Injective f) (b : Injective g) : Scene p X σ τ :=
  ⟨s.mass, s.r.select f a, s.c.select g b, fun i k => s.apart (f i) (g k)⟩

def zip : Sleeve (Sum.elim (fun _ : α => p.R) (fun _ : β => p.C)) X where
  p := Sum.rec s.r.p s.c.p
  apart := by
    rintro (i|i) (k|k) h
    · exact s.r.apart (fun e => h (congrArg _ e))
    · exact s.apart _ _
    · exact (s.apart _ _).symm
    · exact s.c.apart (fun e => h (congrArg _ e))

def joint (i : α) (k : β) : Port (p.R ⊗ₒ p.C) X := (s.apart i k).choose

def cut (e : α × β) := B.ten.port (s.joint e.1 e.2) p.P

theorem joint_l (i k) : (inl ..).trans (s.joint i k) = s.r.p i := (s.apart i k).choose_spec.1

theorem joint_r (i k) : (inr ..).trans (s.joint i k) = s.c.p k := (s.apart i k).choose_spec.2

private theorem same_read (m : B.mass X = 1) (q q' : Port (p.R ⊗ₒ p.C) X)
    (h : (inl ..).trans q = (inl ..).trans q') (k : (inr ..).trans q = (inr ..).trans q') :
    B.ten.port q p.P = B.ten.port q' p.P := by
  apply dist_eq_zero.mp
  rw [← dist_port_one (.inl X p.C) m (by simp [m, p.massC]), ← B.ten.port_trans,
    ← B.ten.port_trans, joint_trans_inl q q' h k, dist_self]

theorem cut_eq (i : α) (k : β) (q : Port (p.R ⊗ₒ p.C) X)
    (l : (inl ..).trans q = s.r.p i) (r : (inr ..).trans q = s.c.p k) :
    s.cut (i, k) = B.ten.port q p.P :=
  same_read s.mass _ _ ((s.joint_l ..).trans l.symm) ((s.joint_r ..).trans r.symm)

theorem cut_trans (q : Port X Y) {i k j l}
    (a : (s.r.p i).trans q = t.r.p j) (b : (s.c.p k).trans q = t.c.p l) :
    B.ten.port q (s.cut (i, k)) = t.cut (j, l) := by
  rw [cut, ← B.ten.port_trans]
  exact (t.cut_eq _ _ _ (by rw [← trans_assoc, s.joint_l]; exact a)
    (by rw [← trans_assoc, s.joint_r]; exact b)).symm

private theorem compare (t : Scene p Y α β) (w : Grid.Expr (α × β)) :
    rk (w.eval s.cut) = rk (w.eval t.cut) := by
  classical
  obtain ⟨q, hq, -⟩ := coupler s.zip t.zip
    (w.inks.image (Sum.inl ∘ Prod.fst) ∪ w.inks.image (Sum.inr ∘ Prod.snd))
  have m : B.mass (X ⊗ₒ Y) = 1 := by simp [s.mass, t.mass]
  rw [← rk_port_one q s.mass m, ← rk_port_one (.inr X Y) t.mass m, port_eval, port_eval]
  refine congrArg rk (w.eval_congr_inks ?_)
  rintro ⟨i, k⟩ h
  simp only [cut, ← B.ten.port_trans]
  apply same_read m
  · rw [← trans_assoc, ← trans_assoc, s.joint_l, t.joint_l]
    exact hq (.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem (Sum.inl ∘ Prod.fst) h))
  · rw [← trans_assoc, ← trans_assoc, s.joint_r, t.joint_r]
    exact hq (.inr k) (Finset.mem_union_right _ (Finset.mem_image_of_mem (Sum.inr ∘ Prod.snd) h))

private theorem square :
    ∃ (D : W) (f : Scene p D ℕ ℕ), ∀ w : Word, rk (w.eval f.cut) = u.r w := by
  obtain ⟨X, m, ⟨a⟩⟩ := u.packs (fun _ => p.R) (fun _ => p.massR)
  obtain ⟨Y, n, ⟨b⟩⟩ := u.packs (fun _ => p.C) (fun _ => p.massC)
  let f : Scene p (X ⊗ₒ Y) ℕ ℕ :=
    ⟨by simp [m, n], a.post (.inl X Y), b.post (.inr X Y),
      fun i k => (Apart.both X Y).through ⟨a.p i, rfl⟩ ⟨b.p k, rfl⟩⟩
  have e : f.cut = p.read a b := by
    ext ⟨i, k⟩
    exact f.cut_eq _ _ _ (inl_trans_tensor ..) (inr_trans_tensor ..)
  exact ⟨_, f, by rw [e]; exact u.presents X Y m n a b⟩

theorem word (s : Scene p X ℕ ℕ) (u : Story p) (w : Word) :
    rk (w.eval s.cut) = u.r w := by
  obtain ⟨_, v, h⟩ := square u
  exact (s.compare v w).trans (h w)

include u in
theorem block : ∃ D, Nonempty (Scene p D ℕ ℕ) := by
  obtain ⟨D, f, _⟩ := square u
  exact ⟨D, ⟨f⟩⟩

end Scene

def crop (f : α → σ) (g : β → τ) : Pic σ τ → Pic α β := fun z i j => z (f i) (g j)

theorem crop_ms (f : α → σ) (g : β → τ) : Measurable (crop f g) := by unfold crop; fun_prop

private theorem enum (α : Type) [Countable α] [Infinite α] : Nonempty (ℕ ≃ α) := by
  obtain ⟨_⟩ := nonempty_denumerable α
  exact ⟨(Denumerable.eqv α).symm⟩

namespace Scene

variable (s : Scene p X α β) (t : Scene p Y σ τ) (u : Story p)

def Exposes (ν : Measure (Pic α β)) : Prop :=
  ∀ (a : ℕ → α) (b : ℕ → β), Injective a → Injective b → ν.map (crop a b) = u.μ

variable [Countable α] [Countable β] [Infinite α] [Infinite β]

private theorem pic_ext {m n : B.Label X (Pic α β)} (hm : Exposes u m.measure)
    (hn : Exposes u n.measure) (k : ∀ e, m.cell (lamp e) = n.cell (lamp e)) : m = n := by
  obtain ⟨a⟩ := enum α
  obtain ⟨b⟩ := enum β
  have h : m.map _ (crop_ms a b) = n.map _ (crop_ms a b) := by
    refine realize_ext u.law ((m.measure_map ..).trans (hm _ _ a.injective b.injective))
      ((n.measure_map ..).trans (hn _ _ a.injective b.injective)) ?_
    rintro ⟨i, j⟩
    rw [m.cell_map (light_clopen _).1.measurableSet, n.cell_map (light_clopen _).1.measurableSet]
    exact k (a i, b j)
  have e : crop a.symm b.symm ∘ crop a b = id := by ext; simp [crop]
  have rev (p : B.Label X (Pic α β)) :
      (p.map _ (crop_ms a b)).map _ (crop_ms a.symm b.symm) = p := by
    simp only [p.map_map, e, p.map_id]
  rw [← rev m, h, rev]

variable [B.Complete]

theorem exists_panel :
    ∃ p : B.Label X (Pic α β), Exposes u p.measure ∧ ∀ e, p.cell (lamp e) = s.cut e := by
  obtain ⟨a⟩ := enum α
  obtain ⟨b⟩ := enum β
  let t := s.sub _ _ a.injective b.injective
  obtain ⟨m, hm, mc⟩ := realize u.law t.cut (t.word u)
  refine ⟨m.map _ (crop_ms a.symm b.symm), fun f g hf hg => ?_, ?_⟩
  · rw [m.measure_map, Measure.map_map (crop_ms _ _) (crop_ms _ _), hm]
    exact (u.law.exchange _ _ (a.symm.injective.comp hf) (b.symm.injective.comp hg)).map_eq
  · rintro ⟨i, k⟩
    rw [m.cell_map (lamp_ms _)]
    refine (mc (a.symm i, b.symm k)).trans ?_
    rw [cut]
    refine (s.cut_eq _ _ _ ((t.joint_l ..).trans ?_) ((t.joint_r ..).trans ?_)).symm
    · exact congrArg s.r.p (a.apply_symm_apply i)
    · exact congrArg s.c.p (b.apply_symm_apply k)

def panel := (s.exists_panel u).choose

theorem reveals : Exposes u (s.panel u).measure := (s.exists_panel u).choose_spec.1

theorem cell_lamp (e) : (s.panel u).cell (lamp e) = s.cut e := (s.exists_panel u).choose_spec.2 _

theorem shot (f : α → ℕ) (g : β → ℕ) (hf : Injective f) (hg : Injective g) :
    MeasurePreserving (crop f g) u.μ (s.panel u).measure := by
  obtain ⟨a⟩ := enum α
  obtain ⟨b⟩ := enum β
  refine ⟨crop_ms _ _, ?_⟩
  have e : crop a.symm b.symm ∘ crop a b = id := by ext; simp [crop]
  rw [← Measure.map_id (μ := (s.panel u).measure), ← e, ← Measure.map_map (crop_ms ..) (crop_ms ..),
    s.reveals u a b a.injective b.injective]
  have k : (u.μ.map (crop f g)).map (crop a b) = u.μ := by
    rw [Measure.map_map (crop_ms ..) (crop_ms ..)]
    exact (u.law.exchange _ _ (hf.comp a.injective) (hg.comp b.injective)).map_eq
  conv_rhs => rw [← k, Measure.map_map (crop_ms ..) (crop_ms ..), e, Measure.map_id]

variable [Countable σ] [Countable τ] [Infinite σ] [Infinite τ]

theorem reads (q : Port X Y) (j : RankHom (B.pred X) (B.pred Y)) (eq : ∀ x, j x = B.ten.port q x)
    (f : α → σ) (g : β → τ) (hf : Injective f) (hg : Injective g)
    (r : ∀ i, (s.r.p i).trans q = t.r.p (f i))
    (c : ∀ k, (s.c.p k).trans q = t.c.p (g k)) :
    (t.panel u).Read ((s.panel u).push j) (crop f g) := by
  have hj : j.scale = 1 := by
    have h := j.rk_apply ⊤
    simpa [s.mass, t.mass] using h.symm
  refine ⟨crop_ms .., pic_ext u ?_ ?_ ?_⟩
  · intro a b ha hb
    rw [Meter.measure_map, Measure.map_map (crop_ms ..) (crop_ms ..)]
    exact t.reveals u _ _ (hf.comp ha) (hg.comp hb)
  · rw [Meter.measure_push, hj, ENNReal.ofReal_one, one_smul]; exact s.reveals u
  · rintro ⟨i, k⟩
    rw [Meter.cell_map _ (lamp_ms _), Meter.cell_push, eq, s.cell_lamp,
      s.cut_trans t q (r i) (c k)]
    exact t.cell_lamp u (f i, g k)

end Scene

/-- There is a rank homomorphism as at `Scene.reads` for any port. -/
theorem rankHom_port_exists (B : WireSys W) (q : Port X Y) :
    ∃ h : RankHom (B.pred X) (B.pred Y), ∀ x, h x = B.ten.port q x := by
  cases q with
  | mk Z e =>
    refine ⟨(B.rankIso e).comp (B.rankCyl Z), fun x => ?_⟩
    rw [B.ten.port_mk]; rfl

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
