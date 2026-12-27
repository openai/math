module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Message
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkCris
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.FlareEdge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Horizontal column on slots with the p-pin

At the p sensor we use an integral representative to sufficient
order of the Frobenius fixed crystalline period column, multiplied
by our clearing denominator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
open _root_.CategoryTheory CategoryTheory P2 P3 Common.Hodge SharedCat Filter

variable (m : Msg)

abbrev localRep := m.A.obj.localRep m.p

def period (d : ℕ) : m.localRep.DC :=
  d • m.input.period

lemma fixed (d : ℕ) :
    Cris.phi (base m.p) _ (m.period d) = m.period d := by
  unfold period
  rw [map_nsmul]
  exact congrArg (d • ·) (m.input.phi)

abbrev Clear (c : ℝ) (N d : ℕ) :=
  m.localRep.Clear c N (m.period d)


lemma clear_power (c : ℝ) (N : ℕ) :
    ∃ k : ℕ, ∀ d, m.p.val ^ k ∣ d → m.Clear c N d := by
  obtain ⟨k,h⟩ := ((m.A.height_spec.localRep m.p).isDR.eventually_clear c N
    (m.input.period)).exists
  refine ⟨k,?_⟩
  rintro _ ⟨x,rfl⟩
  unfold Clear period
  rw [← Nat.cast_smul_eq_nsmul ℚ_[m.p],mul_comm,Nat.cast_mul,Nat.cast_pow,mul_smul]
  simpa using h.smul x

lemma clear (c : ℝ) (N : ℕ) : ∀ᶠ d in clears, m.Clear c N d :=
  let ⟨_,h⟩ := m.clear_power c N
  clears_iff.mpr ⟨_, pow_pos m.p.2.pos _, h⟩

def depth (s : Cut ℝ) : ℕ :=
  ⌈s.val / Phase.period m.p * m.p⌉₊

structure Loaded (s : Cut ℝ) (c : ℝ) (d : ℕ) : Prop where
  paid : m.Paid d
  clear : m.Clear c (m.depth s) d

lemma load (s : Cut ℝ) (c : ℝ) : ∀ᶠ d in clears, m.Loaded s c d :=
  (m.clears_paid.and (m.clear c _)).mono fun _ h => ⟨h.1,h.2⟩

variable {I : Type} [Finite I] [LinearOrder I] {R : Realization} [R.World]
  {ℓ : Nat.Primes}

abbrev Dials (S : Sense R ℓ I) (ps : List (Cut (STw ℓ I))) (i : I) (s : Cut ℝ) : Prop :=
  S.Restr ((m.key i s).scuts ℓ) ps


def late (S : Sense R m.p I) (ps) (i : I) (c : ℝ) (d : ℕ) :
    S.slot 1 ps ⟶ S.slot (m.word i c) ps :=
  Classical.epsilon fun f =>
    ∃ N u, m.localRep.Shines c N (m.period d) u ∧ ∃ h : S.Flood ps i N,
      f = S.puff (m.word i c) none (by simp [word]) h.moored (Brume.ofMist m.p ∘ u)

/-- The sensor column. -/
def send (S : Sense R ℓ I) (ps) (i : I) (c : ℝ) (d : ℕ) :
    S.slot 1 ps ⟶ S.slot (m.word i c) ps :=
  if e : ℓ = m.p then by subst ℓ; exact m.late S ps i c d
  else (((m.op i 0 c d).eval S ps).relax (by rw [op_cost]; simp)).nat


variable {m} {S : Sense R ℓ I} {ps qs : List (Cut (STw ℓ I))} {i : I} {c : ℝ} {d : ℕ} {s : Cut ℝ}

lemma send_away (e : ℓ ≠ m.p) :
    m.send S ps i c d = (((m.op i 0 c d).eval S ps).relax (by rw [op_cost]; simp)).nat := dite_eq_right e

lemma Dials.listens (h : m.Dials S ps i s) : S.Listens ps (m.key i 0) :=
  (Sense.Restr.listens (k := m.key i s) h)

section Here
variable {S' : Sense R m.p I} {ps' : List (Cut (STw m.p I))}

lemma Dials.flood (h : m.Dials S' ps' i s) :
    S'.Flood ps' i (m.depth s) := by
  have k : S'.Killed ps' (STw.width m.p i s) := h.killed <| List.mem_singleton.mpr <|
    Subtype.ext <| (STw.coe_width_ofTT ..).trans (STw.ofTT_unary ..)
  apply k.flood_width
  rw [← div_le_iff₀ (Phase.period_pos _),le_div_iff₀ (by exact_mod_cast m.p.2.pos)]
  exact Nat.le_ceil _

private lemma eps_eq {α : Sort*} [Nonempty α] {P : α → Prop} {x : α} (h : ∃ a, P a)
    (e : ∀ a, P a → a = x) : Classical.epsilon P = x := e _ (Classical.epsilon_spec h)

lemma send_here {N u} (h : S'.Flood ps' i N)
    (hu : m.localRep.Shines c N (m.period d) u) :
    m.send S' ps' i c d =
      S'.puff (m.word i c) none (by simp [word]) h.moored (Brume.ofMist m.p ∘ u) := by
  rw [send,dite_eq_left rfl]
  change m.late _ _ _ _ _ = _
  unfold late
  apply eps_eq
  · exact ⟨_,_,_,hu,h,rfl⟩
  rintro _ ⟨M,v,hv,k,rfl⟩
  rcases le_total M N with l|l
  · exact S'.puff_shines_eq _ k hv (hu.mono l)
  · exact S'.puff_shines_eq _ h (hv.mono l) hu

end Here


lemma op_heard (h : m.Paid d) (e : ℓ ≠ m.p) (k : S.Listens ps (m.key i 0)) (t : Cut ℝ) (c : ℝ) :
    (m.op i t c d).Heard S ps :=
  (m.op_single i t c d).heard (m.op_ready _ _ _ S _ h e) k

lemma res_send (h : m.Loaded s c d) (k : m.Dials S ps i s) (r : S.Restr ps qs) :
    S.res _ r ≫ m.send S qs i c d =
      m.send S ps i c d ≫ S.res _ r := by
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨u,a⟩ := h.clear
    rw [send_here (k.flood.res r) a, send_here k.flood a]
    exact S.res_puff _ none (by simp [word]) k.flood.moored _ r
  · rw [send_away e, send_away e]
    ext t : 2
    exact (op_heard h.paid e k.listens 0 c).res_eval r t t (by rw [op_cost]; simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
