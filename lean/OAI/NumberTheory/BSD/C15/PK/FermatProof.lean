module

public import OAI.NumberTheory.BSD.C15.PK.Chain
public import OAI.NumberTheory.BSD.C15.PK.Fermat
public import OAI.NumberTheory.BSD.C15.Independent.Detection
import OAI.NumberTheory.BSD.C15.Pencil.Alignment
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.C13.CashRat

noncomputable section
namespace OAI.NumberTheory.BSD.C15.PK.FermatProof

open ShaFiniteness Stage Obj Lit Mixed AC
open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen BSD.CashRat

variable {X : Case} {S : ArithSys} {F : Bank X S} {P : S.A.Point}
variable {s t u r : Shape} {i j k : Axis} {c : Weier}
variable {n : ℕ} {q : Nat.Primes}

variable [TestAPI] [SplitAPI]

theorem toLeft {p : Option Nat.Primes} {a : Width} {f : MarkVal} {v : ℚ} {V}
    (hp : PlaceOK S P p) (h : s.Join t r)
    (hf : (sectionsPK X.E s.z p).Sec a f)
    (hk : (F.test P p r V).Kill a f v) :
    V ≤ F.prect P s t r (F.powHom P (s.dec (v • a)) s f v).dker ⊤ := by
  have g := hf.step h.left v
  have h' := h.dec_left g.width
  rw [← F.powHom_dker_left h h' g hp hf hk.pos.le]
  exact hk.le_dker hp ((hf.mono h.z_left).step h.valid v)

theorem descend {p : Option Nat.Primes} {a : Width} {f : MarkVal} {v : ℚ}
    (hp : PlaceOK S P p) (h : s.Join t r)
    (hf : (sectionsPK X.E s.z p).Sec a f)
    (J : (F.obj s).DCut)
    {U : (F.obj t).DCut} {Z} (hu : 0 < len U)
    (hz : Z ≤ P.dspec _ U) (hl : 0.98 * len U ≤ len Z)
    (hk : (F.test P p r (F.prect P t s r Z (P.dspec _ J))).Kill a f v) :
    ∃ V ≤ P.dspec _ J, 0.98 * len J ≤ len V ∧ (F.test P p s V).Kill a f v := by
  let K := (F.powHom P (s.dec (v • a)) s f v).dker
  refine ⟨P.dspec _ J ⊓ K, inf_le_left, ?_, F.kill_dec hf hk.pos inf_le_right⟩
  rw [F.prect_comm P h.symm] at hk
  have le : F.prect P s t r (P.dspec _ J) Z ≤
      F.prect P s t r (P.dspec _ J ⊓ K) (P.dspec _ U) := by
    rw [← inf_top_eq (a := P.dspec _ U), F.prect_inf P h]
    exact le_inf (F.prect_mono P _ _ _ le_rfl hz) (toLeft hp h hf hk)
  have ll := len_mono le
  rw [F.len_prect_dspec_left P h, F.len_prect_dspec_right P h] at ll
  rw [← mul_le_mul_iff_of_pos_right hu, mul_comm 0.98, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl J.len_nonneg).trans ll

variable [MarkAPI] [SupOrdAPI]

public theorem spectator [DetectionAPI] : SpectatorAPI where
  exists_not_kill_pencil_join {X S} F {P q} hp hq {s t r} h {i w} hy c
      {u} hu hw {U} hn := by
    by_contra! hk
    let K (j) := (F.powHom P (s.dec (u • c.weight i)) s (c.pencil X.E i j) u).dker
    have a := c.pairPK X.E hy.mem hq
    have g : U ≤ ⨅ j, F.prect P s t r (K j) ⊤ :=
      le_iInf (fun j => toLeft hp h (a j) (hk j))
    have eq : ⨅ j, K j = ⊥ := F.detect_unary hp hq hy c hu hw ((a 0).step h.left u)
    rw [← F.prect_iInf_left P h, eq, F.prect_bot_left] at g
    exact hn (bot_unique g)

variable [SpectatorAPI]

omit [SplitAPI] in
/-- In the triple tensor, the three bracket tests force the Fermat test. -/
theorem links {V : (P.obj (F.obj r)).DCut}
    (j₁ : s.Join (t+u) r) (j₂ : t.Join (s+u) r)
    (h₁₃ : s.Join u (s+u)) (h₂₃ : t.Join u (t+u))
    (hp : PlaceOK S P (some q)) (hq : X.E.Good q)
    (hn : 0 < n)
    (hs : s.Unary i n)
    (ht : t.Unary j (q.val*n : ℕ))
    (hk : k ∈ u.z)
    (h0 : (F.test P (some q) r V).Kill 0 q.val (0.0001*n))
    (h1 : (F.test P (some q) r V).Kill (c.weight i + q.val • c.weight j)
      (bracket (c.pencil X.E i) (c.pencil X.E j ^ q.val)) (0.03*n))
    (h2 : (F.test P (some q) r V).Kill (c.weight i + c.weight k)
      (bracket (c.pencil X.E i) (c.pencil X.E k)) (1e-5*n))
    (h3 : (F.test P (some q) r V).Kill (c.weight j + c.weight k)
      (bracket (c.pencil X.E j) (c.pencil X.E k)) (1e-5*((q.val*n : ℕ) : ℚ))) :
    (F.test P (some q) r V).Kill (c.weight k + q.val • c.weight k)
      (fermat q.val (c.pencil X.E k)) (0.05*n) := by
  have good : ∀ p, some q = some p → X.E.Good p := by rintro p h; cases h; exact hq
  have a := c.pairPK X.E hs.mem good
  have b := c.pairPK X.E ht.mem good
  have d := c.pairPK X.E hk good
  have pn : 0 < (n : ℚ) := Nat.cast_pos.mpr hn
  have pq : 0 < (q.val : ℚ) := Nat.cast_pos.mpr q.prop.pos

  -- Across Frobenius, paying 0.0001*n for q.
  rw [Nat.cast_mul, mul_left_comm] at h3
  have h4 := h3.frobenius q.prop (b.mono j₂.z_left)
    ((d.mono h₁₃.z_right).mono j₂.z_right) h0

  -- Compose twice, cancelling first the q-th powered j-pencil
  -- then the i-pencil. No width condition on k.
  have h5 := h1.chain_pow h4 hp good j₂ ht (a.mono h₁₃.z_left)
    ((d.mono h₁₃.z_right).pow _) q.prop.pos
    (by rw [Nat.cast_mul]; cash only [mul_pos pq pn])
  have h6 := h2.swap.chain h5 hp good j₁ hs (d.mono h₂₃.z_right)
    ((d.mono h₂₃.z_right).pow _) (by cash only [pn])
  exact h6.mono (by cash only [pn])

/-- Apply links to the rectangle of the comparison kernel with J, then remove the
comparison factors using length. -/
theorem pass
    (hp : PlaceOK S P (some q)) (hq : X.E.Good q) (hn : 0 < n)
    (hs : s.Unary i n) (ht : t.Unary j (q.val*n : ℕ))
    (hu : u.Valid) (hk : k ∈ u.z)
    (a : s.Apart t) (b : s.Apart u) (d : t.Apart u)
    (h0 : ∀ r : Shape, r.Valid → ∀ V, (F.test P (some q) r V).Kill 0 q.val (0.0001*n))
    {T : (F.obj s).DCut} {U : (F.obj t).DCut} (hT : T ≠ ⊥) (hU : U ≠ ⊥)
    {Z} (hz : Z ≤ P.dspec _ (F.rect s t (s+t) T U))
    (hl : 0.98 * len (F.rect s t (s+t) T U) ≤ len Z)
    (h1 : (F.test P (some q) (s+t) Z).Kill (c.weight i + q.val • c.weight j)
      (bracket (c.pencil X.E i) (c.pencil X.E j ^ q.val)) (0.03*n))
    {J : (F.obj u).DCut}
    (h2 : F.Aligned s u i k T J (1e-5*n))
    (h3 : F.Aligned t u j k U J (1e-5*((q.val*n : ℕ) : ℚ))) :
    ∃ V ≤ P.dspec _ J, 0.98 * len J ≤ len V ∧
      (F.test P (some q) u V).Kill (c.weight k + q.val • c.weight k)
        (fermat q.val (c.pencil X.E k)) (0.05*n) := by
  have good : ∀ p, some q = some p → X.E.Good p := by rintro p h; cases h; exact hq
  have ab := hs.toValid.join ht.toValid a
  have ac := hs.toValid.join hu b
  have bc := ht.toValid.join hu d
  have j₁ : s.Join (t+u) (s+t+u) :=
    ⟨hs.toValid, bc.valid, (Shape.apart_add_right ..).mpr ⟨a,b⟩, (add_assoc ..).symm⟩
  have j₂ : t.Join (s+u) (s+t+u) :=
    ⟨ht.toValid, ac.valid, (Shape.apart_add_right ..).mpr ⟨a.symm,d⟩, by ac_rfl⟩
  have j₃ := ab.valid.join hu ((Shape.apart_add_left ..).mpr ⟨b,d⟩)
  have pos : 0 < len (F.rect s t (s+t) T U) := by
    rw [F.len_rect ab]
    exact mul_pos (lt_of_le_of_ne T.len_nonneg (Ne.symm (mt len_eq_zero.mp hT)))
      (lt_of_le_of_ne U.len_nonneg (Ne.symm (mt len_eq_zero.mp hU)))
  apply descend hp j₃.symm ((c.pairPK X.E hk good).fermat _) J pos hz hl
  rw [F.dspec_rect P ab] at hz
  have bound := F.prect_mono P _ _ (s+t+u) hz (le_refl (P.dspec _ J))
  refine links j₁ j₂ ac bc hp hq hn hs ht hk (h0 _ j₃.valid _)
    (h1.prect_left hp j₃ _) ?_ ?_
  · refine Test.Kill.thin ?_ bound
    rw [F.prect_comm P ab, F.prect_assoc P ab.symm j₃ ac j₂]
    exact (h2.dspec hp good ac hs.mem hk c).prect_right hp j₂ _
  · refine Test.Kill.thin ?_ bound
    rw [F.prect_assoc P ab j₃ bc j₁]
    exact (h3.dspec hp good bc ht.mem hk c).prect_right hp j₁ _

public theorem result : FermatAPI where
  primeField {_ X S F i c n ρ q T U} hc hn ht hρ hq hT hU {s j J} hs hj a₁ a₂ h₁ h₂ k := by
    obtain ⟨Z,hz,hl,hk⟩ := hc ht k
    refine pass (placeOK_local S q ht) hq hn
      ((slot_valid X i 1).unary c n)
      ((slot_valid X i 2).unary c (q.val*n : ℕ)) hs hj
      (slot_apart (by simp)).line a₁ a₂ ?_ hT hU hz hl hk h₁ h₂
    intro r hr V
    apply F.kill_prime q ht hr
    have : ρ ≤ 0.0001*n := by cash only [hρ, (Nat.cast_le (α := ℚ)).mpr (show 1 ≤ n from hn)]
    exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr this) (logp_pos _).le

end OAI.NumberTheory.BSD.C15.PK.FermatProof
