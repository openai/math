module

public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR Filter
open scoped Topology

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, RankLat (L i)] [RankLat M]

namespace Degree

variable (U : Ultrafilter I) (k : I → ℝ) (D : ∀ i, Degree (L i)) (E : Degree M)

/-- Uniform tails on an interval. Intended when endpoints are eventually regular. -/
def TailsBetween (a b : ∀ i, L i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ i in (U : Filter I),
    k i * ((D i).callBetween (a i) (b i) T + (D i).putBetween (a i) (b i) (-T)) ≤ ε

def Tails : Prop := TailsBetween U k D (fun _ => ⊥) (fun _ => ⊤)

lemma tails_iff : Tails U k D ↔
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ i in (U : Filter I),
      k i * ((D i).call T + (D i).put (-T)) ≤ ε :=
  Iff.rfl

/-- Numerical recovery. This only tests regularity and degree, not the
representative relation itself (pair it with `r.lim x = y`, for instance). -/
structure Recovers (x : ∀ i, L i) (y : M) : Prop where
  eventually_reg : ∀ᶠ i in (U : Filter I), (D i).reg (x i)
  reg : E.reg y
  tendsto : Tendsto (fun i => k i * (D i).d (x i)) U (𝓝 (E.d y))

/-- Numerical liminf bound. The regularity condition is included. -/
def Pays (x : ∀ i, L i) (t : ℝ) : Prop :=
  ∀ s : ℝ, s < t → ∀ᶠ i in (U : Filter I), (D i).reg (x i) ∧ s ≤ k i * (D i).d (x i)

variable {U k D E} {x : ∀ i, L i} {y : M} {t : ℝ}

lemma Pays.eventually_reg (h : Pays U k D x t) :
    ∀ᶠ i in (U : Filter I), (D i).reg (x i) := by
  obtain ⟨s, hs⟩ := exists_lt t
  exact (h s hs).mono fun _ => And.left

lemma Pays.of_tendsto (hr : ∀ᶠ i in (U : Filter I), (D i).reg (x i))
    (ht : Tendsto (fun i => k i * (D i).d (x i)) U (𝓝 t)) : Pays U k D x t :=
  fun _ hs => hr.and (ht.eventually (le_mem_nhds hs))

lemma Recovers.pays (h : Recovers U k D E x y) :
    Pays U k D x (E.d y) := .of_tendsto h.eventually_reg h.tendsto

lemma Recovers.congr (h : Recovers U k D E x y) {x' : ∀ i, L i}
    (he : ∀ᶠ i in (U : Filter I), x i = x' i) :
    Recovers U k D E x' y where
  eventually_reg := by
    filter_upwards [he, h.eventually_reg] with i hi using hi ▸ id
  reg := h.reg
  tendsto := h.tendsto.congr' <| by
    filter_upwards [he] with i hi
    simp only [hi]

end Degree

namespace RLim
variable {U : Ultrafilter I} {k : I → ℝ}
  (r : RLim U k L M) (D : ∀ i, Degree (L i)) (E : Degree M)

abbrev Rec (x : ∀ i, L i) : Prop :=
  Degree.Recovers U k D E x (r.lim x)

structure Relax : Prop where
  closed : E.Closed
  rec_top : r.Rec D E (fun _ => ⊤)
  upper {x : ∀ i, L i} {t : ℝ} : Degree.Pays U k D x t → ↑t ≤ E.extd (r.lim x)
  recover {y : M} : E.reg y → ∃ x, r.lim x = y ∧ r.Rec D E x

def relax : Degree M :=
  have : Nonempty (Degree M) := ⟨0⟩
  Classical.epsilon (r.Relax D)

lemma rec_bot : r.Rec D E (fun _ => ⊥) := by
  unfold Rec
  rw [lim_bot]
  exact ⟨.of_forall fun _ => Degree.reg_bot _, E.reg_bot, by simp⟩

variable {r D E}

namespace Rec

lemma congr' {x x' : ∀ i, L i} (h : r.Rec D E x)
    (he : ∀ᶠ i in (U : Filter I), x i = x' i) :
    r.Rec D E x' := by
  unfold RLim.Rec
  rw [← r.lim_congr he]
  exact h.congr he

end Rec

namespace Relax

lemma pays_iff (h : r.Relax D E) (y : M) (t : ℝ) :
    (∃ x, r.lim x = y ∧ Degree.Pays U k D x t) ↔ ↑t ≤ E.extd y := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact h.upper hx
  · rw [Degree.coe_le_extd]
    rintro ⟨hy,ht⟩
    obtain ⟨x,rfl,hx⟩ := h.recover hy
    exact ⟨x,rfl,fun s hs => hx.pays s (hs.trans_le ht)⟩

lemma unique (h : r.Relax D E) {E' : Degree M} (h' : r.Relax D E') :
    E = E' := by
  refine E.extd_ext E' (fun y => eq_of_forall_le_iff ?_)
  rintro (_|t)
  · exact iff_of_true bot_le bot_le
  · exact (h.pays_iff y t).symm.trans (h'.pays_iff y t)

lemma eq_relax (h : r.Relax D E) : E = r.relax D :=
  h.unique (Classical.epsilon_spec ⟨_,h⟩)

lemma recover_all (h : r.Relax D E) {y} (hy : E.reg y) :
    ∃ x, r.lim x = y ∧ r.Rec D E x ∧ ∀ i, (D i).reg (x i) := by
  classical
  obtain ⟨x,rfl,hx⟩ := h.recover hy
  let x' i := if (D i).reg (x i) then x i else ⊥
  have he : ∀ᶠ i in (U : Filter I), x i = x' i :=
    hx.eventually_reg.mono (fun _ h => (ite_eq_left h).symm)
  refine ⟨x', (r.lim_congr he).symm, hx.congr' he, fun i => ?_⟩
  dsimp only [x']
  split
  · assumption
  · exact Degree.reg_bot _

end Relax
end RLim
end OAI.NumberTheory.BSD
