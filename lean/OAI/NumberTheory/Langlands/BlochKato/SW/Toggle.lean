module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Flash

/-!
# Relay switch between two ports

Its valve uses a rounded scalar l; word formulas for the inverse
column require only multiplying that scalar and the clearing m.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Pipe

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {p : Nat.Primes} {w : W.Dot p}
variable [Fintype T]

namespace Wave

variable (W) [NeZero n]

/-- Square wire. -/
def Path (w : W.Dot p) (j : Bool)
    (a : ∀ z : W.Ω p, Matrix (Sq n) (Sq n) (W.word z)) (X : Box n) :=
  W.circuit w (raw B j) (raw B j) a X

lemma scale (w : W.Dot p) (j : Bool) (m : ℕ) :
    W.Path w j (fun _ => m • 1) ((m:ℝ) • 1) := by
  rw [Nat.cast_smul_eq_nsmul]
  induction m with
  | zero => simp only [zero_smul]; exact (W.circuit w).zero _ _
  | succ m ih =>
    simp only [succ_nsmul]
    exact (W.circuit w).add ih ((W.circuit w).id _)

end Wave

lemma listen_mix (m : ℕ) (f g : W.Song p)
    (a c : WordMat B (W.width (p:=p)) (Sq n) (ReelIx n T)) (z x) :
    listen (m • f - g) (m • a - c) z x = m • listen f a z x - listen g c z x := by
  have h : blowUp n ((m • f - g) z) = m • blowUp n (f z) - blowUp n (g z) := by
    change blowUp n (m • f z - g z) = _
    rw [sub_eq_add_neg, ← neg_one_smul ℤ, blowUp_add,blowUp_smul,blowUp_smul,
      neg_one_smul, ← sub_eq_add_neg]
  rw [listen,h,listen,listen,Pi.sub_apply,Pi.smul_apply,sub_mulVec,sub_mulVec,
    smul_mulVec,smul_mulVec,smul_add]
  abel

section
variable {k : ℕ} {a c : Cable T} (ne : a ≠ c) (m : ℕ) (l : B.D.W k)

namespace Head

def toggle (h : Head B T k) := h.post (route ne (relayValve m l))

variable (h : Head B T k)

lemma toggle_level (e : h.Level) : (h.toggle ne m l).Level := e.post _

lemma toggle_pair (x) :
    pair a c ((h.toggle ne m l).get x) = (relayValve m l).run (pair a c (h.get x)) :=
  route_pair ne ..

lemma toggle_swap (x y) :
    pair a c (h.get x) = pair a c (h.get y) ↔
      pair a c ((h.toggle ne m l).get x) = pair a c ((h.toggle ne m l).get y) := by
  rw [toggle_pair,toggle_pair, (relayValve m l).inj.eq_iff]

lemma toggle_same (i : Track T) (ha : i ≠ some a) (hc : i ≠ some c) :
    (h.toggle ne m l).parts.get i = h.parts.get i := by
  cases i
  · rfl
  · simp only [ne_eq,Option.some.injEq] at ha hc
    exact funext fun x => route_off ne _ ha hc (h.get x)

lemma toggle_left (x) : (h.toggle ne m l).get x a = m • h.get x a - h.get x c :=
  congrArg Prod.fst (h.toggle_pair ne m l x)

lemma toggle_moves {x u v}
    (ha : h.Moves u (Pi.single a (l • x)))
    (hc : h.Moves v (Pi.single c (m • (l • x) - x))) :
    (h.toggle ne m l).Moves (u+v) (Pi.single a x) := by
  let q := route ne (relayValve m l (V:=DrumVec B k))
  let r : RollVec B T k := Pi.single a (l • x) + Pi.single c (m • (l • x) - x)
  have t : pair a c (q.run r) = (x,0) := by
    rw [route_pair]
    simp [relayValve,pair,r,ne,ne.symm]
  have e : q.run r = Pi.single a x := by
    funext d
    by_cases e : d = a
    · rw [e, Pi.single_eq_same]; exact congrArg Prod.fst t
    rw [Pi.single_eq_of_ne e]
    by_cases f : d = c
    · rw [f]; exact congrArg Prod.snd t
    rw [route_off _ _ e f]
    simp [r,e,f]
  rw [← e]
  exact (ha.add hc).post q

end Head
end

def latch (u v : ℝ) (m : ℕ) := fuse u v / (u * m)

lemma latch_id {u v : ℝ} {m : ℕ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < (m:ℝ)) :
    latch u v m * u = fuse u v / m ∧
      (m * latch u v m - 1) * (v/m) = -(fuse u v / m) := by
  unfold latch fuse
  constructor
  · field_simp
  · field_simp; ring

variable [NeZero n]

lemma Port.toggle {a c : Cable T} (ne : a ≠ c) {A : Scan W p T} {j f g m u v U V}
    (ha : Port H w A a j f 1 u U) (hc : Port H w A c j g m v V) :
    Port H w (fun z => (A z).toggle ne m (W.pick z.1 (latch u v m)))
      a j (m • f - g) m (fuse u v) (U-V) := by
  refine ⟨hc.mp,fuse_pos ha.pos hc.pos,?_,?_⟩
  · obtain ⟨x,rx,ex⟩ := ha.row
    obtain ⟨y,ry,ey⟩ := hc.row
    refine ⟨m • x - y,
      ((rx.mul (W.scale w j m)).sub ry).congr (.of_forall fun _ => ?_) ?_,?_⟩
    · rw [Matrix.smul_mul,Matrix.one_mul]; rfl
    · rw [Matrix.smul_mul,Matrix.one_mul,Nat.cast_one,one_smul,smul_sub]
    · filter_upwards [ex,ey] with z hx hy r
      rw [Head.toggle_left, hx, hy, listen_mix]
  · obtain ⟨x,rx,ex⟩ := ha.col
    obtain ⟨y,ry,ey⟩ := hc.col
    let L := latch u v m
    let Q := W.circuit w
    have p₁ := W.round w j L
    have p₂ : W.Path w j (fun z => m • (W.pick z.1 L • 1) - 1) ((m * L - 1) • 1) := by
      refine Q.congr (Q.sub (Q.mul (W.scale w j m) p₁) (Q.id _)) (.of_forall fun _ => ?_) ?_
      · rw [Matrix.smul_mul,Matrix.one_mul]; rfl
      · rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,sub_smul,one_smul]
    have pc := (rx.mul p₁).add (ry.mul p₂)
    rw [Matrix.mul_smul, Matrix.mul_one,Matrix.mul_smul, Matrix.mul_one, Nat.cast_one,
      div_one, smul_smul,smul_smul] at pc
    obtain ⟨e,h⟩ := latch_id ha.pos hc.pos hc.mp
    rw [e,h,neg_smul, ← sub_eq_add_neg, ← smul_sub, ← conjTranspose_sub] at pc
    refine ⟨_,pc,?_⟩
    filter_upwards [ex,ey] with z hx hy r
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec,
      smul_mulVec, smul_mulVec, one_mulVec]
    exact Head.toggle_moves ne _ _ _ (hx _) (hy _)

end OAI.NumberTheory.Langlands.BlochKato.SW
