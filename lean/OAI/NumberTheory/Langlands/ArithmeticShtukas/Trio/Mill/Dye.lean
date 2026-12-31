module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Thread
import OAI.NumberTheory.Langlands.Wires.Offset

/-!
# Reading lengths and inclusions in a dyed (UL) window
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}

variable [Serre.Available.{0}] [Brew]
variable {A B : m.spool} {t u : ℝ}

abbrev raw (t) (A : m.spool) := m.U.RawCut m.Aseq t A
abbrev drop (p : m.raw t A) := m.U.bsub m.Aseq t A p

abbrev col (i) (f : Mor A B) := (m.pass i).map f
abbrev edge (t i) (f : Mor A B) := (c.EV t).map (m.col i f)
abbrev post (f : Mor A B) (p : Sb (m.ev t A)) := ((m.ev t).map f).push p

lemma drop_len (p : m.raw t A) :
    Tendsto (fun i => rk (p i)) m.U.f (𝓝 (rk (m.drop p))) :=
  m.U.bsub_len ..

lemma drop_post (f : Mor A B) (p : m.raw t A) :
    m.drop (A := B) (fun i => c.post (m.col i f) (p i)) =
      m.post f (m.drop p) :=
  (m.U.bsub_push ..).trans (congrArg (fun g => Mor.push g (m.drop p)) (m.U.bedge_map ..))

lemma drop_down (h : u ≤ t) (p : m.raw t A) :
    m.drop (A := A) (fun i => (c.A.W.down h _).push (p i)) =
      (m.E.W.down h _).push (m.drop p) :=
  (m.U.bsub_push ..).trans (congrArg (fun g => Mor.push g (m.drop p)) (m.U.bedge_down ..))

lemma drop_free (p : m.raw t A) (hp : ∀ i, c.A.R.SupportsSb ⊥ (p i)) :
    m.E.R.SupportsSb ⊥ (m.drop p) := by
  have h : Function.Surjective (m.U.bmove m.Aseq) := m.U.cls_surjective
  intro u v _
  obtain ⟨u,rfl⟩ := h u
  obtain ⟨v,rfl⟩ := h v
  rw [drop,← m.U.bsub_move,← m.U.bsub_move]
  exact congrArg _ (funext fun i => hp i (by
    intro t ht; rw [le_bot_iff.mp ht]; simp))

lemma post_len (f : Mor A B) (p : m.raw t A) :
    Tendsto (fun i => rk (c.post (m.col i f) (p i))) m.U.f (𝓝 (rk (m.post f (m.drop p)))) := by
  rw [← m.drop_post]
  exact m.drop_len _

lemma sends_drop (f : Mor A B) (p : m.raw t A) (q : m.raw t B)
    (h : ∀ᶠ i in m.U.f, c.sends (m.col i f) (p i) (q i)) :
    m.post f (m.drop p) ≤ m.drop q := by
  rw [← m.drop_post]
  exact m.U.bsub_mono_ae _ _ _ h

lemma edge_eq (f g : Mor A B) (h : ∀ᶠ i in m.U.f, m.edge t i f = m.edge t i g) :
    (m.ev t).map f = (m.ev t).map g :=
  (m.U.bedge_map ..).symm.trans ((m.U.bedge_congr_ae _ _ _ _ _ h).trans (m.U.bedge_map ..))

def cost (t) (f : Mor A B) := rk (((m.ev t).map f).ker)

lemma cost_lim (f : Mor A B) (t) :
    Tendsto (fun i => c.cost t (m.col i f)) m.U.f (𝓝 (m.cost t f)) := by
  have e : m.drop (A := A) (fun i => (m.edge t i f).ker) = ((m.ev t).map f).ker :=
    (m.U.bsub_ker ..).trans (congrArg _ (m.U.bedge_map ..))
  rw [cost, ← e]
  exact m.drop_len _

lemma drop_range (f : Mor A B) (t) :
    m.drop (A := B) (fun i => (m.edge t i f).range) = ((m.ev t).map f).range :=
  (m.U.bsub_range ..).trans (congrArg _ (m.U.bedge_map ..))

lemma drop_tau (A : m.spool) (s t) :
    m.drop (A := A) (t := t) (fun _ => (tau s _).range) = (tau s _).range :=
  (m.U.bsub_range ..).trans (congrArg _ (m.U.bedge_tau ..))

lemma delay (f g : m.E.W.Mat A B) (s)
    (h : ∀ t, 0 < t → t < s → m.k f t = m.k g t) :
    m.E.W.Delay (f - g) s := by
  apply Wires.delay_closed
  intro t ht
  rcases le_or_gt t 0 with hn|hp
  · exact Wires.delay_nonpos hn
  · rw [Wires.Delay,m.E.W.coeff_sub]
    exact sub_eq_zero.mpr (h t hp ht)

lemma ext (f g : m.E.W.Mat A B)
    (h : ∀ t, 0 < t → m.k f t = m.k g t) : f = g :=
  sub_eq_zero.mp <| m.E.W.coeff_ext <| fun d =>
    (m.delay f g d (fun t ht _ => h t ht)).trans (m.E.W.coeff_zero ..).symm

lemma tiny (ht : t ≤ 0) (f : m.E.W.Mat A B) : m.k f t = 0 :=
  Wires.delay_nonpos ht

variable [HavePrior]

lemma Row.quota {m : c.Mill} (P : m.Row) : m.E.W.rank P.T = P.size :=
  tendsto_nhds_unique (m.U.tendsto_spoolRank m.Aseq P.T)
    (tendsto_const_nhds.congr (fun i => (P.rank i).symm))

lemma weight {a} (ha : 0 ≤ a) : m.E.W.rank (m.T a) = a :=
  (m.whole a).quota.trans (m.size ha)

lemma worth {a} (ha : 0 ≤ a) (t) : len _ (m.ev t (m.T a)) = max t 0 * a := by
  rw [ev, Wires.len_eval,m.weight ha]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
