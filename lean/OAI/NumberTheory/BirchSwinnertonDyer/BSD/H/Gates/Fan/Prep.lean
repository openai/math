module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan.Trim

@[expose] public section
noncomputable section

/-!
# Preliminary patches for a two-axis certificate

After sign setup with scale T, bin axis one all slots. On axis two bin
x and y on reference line k (z already negative on a paired line).
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan

def probe (k : Line) (z : Slot) (q : Bool) : Triple Line :=
  fun i => if i = z then k.paired q else k

lemma probe_axis (k z q i) : (probe k z q i).axis = k.axis := by
  unfold probe; split <;> rfl

variable {W : Type} [CommRing W] {α : Type} {s : Scene W α}

/-- Sign scale T; fine mesh 1/V. -/
structure Preliminary (s : Scene W α) (x y z : Slot) (l k : Line) (q : Bool)
    (A B : Triple Span) (T V R : ℝ) : Prop where
  bounded (i) : Bounded s i R
  hA (i) : Holds s i l (A i)
  hB (i) : Holds s i (probe k z q i) (B i)
  bA (i) : (A i).bound T
  bB (i) : (B i).bound T
  wA (i) : (A i).width ≤ 1/V
  wB (i) : (B i).width ≤ 1/V
  gap : 1/T ≤ (A x).a - (A y).a
  neg : (B z).b ≤ -(1/T)

variable {x y z : Slot} {l k : Line} {q : Bool}

private lemma intervals {T} (t : 1 ≤ T)
    (xy : x ≠ y) (h : Signs s x y z l k q T) :
    ∃ A B : Triple Span, (∀ i, (A i).bound T) ∧ (∀ i, (B i).bound T) ∧
      (∀ i, Holds s i l (A i)) ∧ (∀ i, Holds s i (probe k z q i) (B i)) ∧
      1/T ≤ (A x).a ∧ (A y).b ≤ 0 ∧ (B z).b ≤ -(1/T) := by
  have n := zero_lt_one.trans_le t
  have p := one_div_pos.mpr n
  have r : 1/T ≤ T := (by simpa using one_div_le_one_div_of_le zero_lt_one t :
    1/T ≤ 1).trans t
  let f := Span.full T n.le
  let u : Span := ⟨1/T,T,r⟩
  let v : Span := ⟨-T,-(1/T),neg_le_neg r⟩
  have bf : f.bound T := Span.bound_full ..
  have bu : u.bound T := ⟨(show -T ≤ 1/T by linarith),le_rfl⟩
  have bv : v.bound T := ⟨le_rfl,(show -(1/T) ≤ T by linarith)⟩
  obtain ⟨b,hx,hy,hz⟩ := h
  refine ⟨fun i => if i = x then u else if i = y then v else f,
    fun i => if i = z then v else f, ?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  · intro i; dsimp only; split_ifs <;> assumption
  · intro i; dsimp only
    split_ifs with e g
    · rw [e]; exact hx
    · rw [g]; exact hy
    · exact b i l
  · intro i; dsimp only
    unfold probe
    split
    · subst i; exact hz
    · exact b i k
  · simp [u]
  · simpa [xy.symm,v] using p.le
  · simp [v]

lemma Fit.preliminary [Shop W] [Fintype α]
    {M : Clock W} {D : α → ℝ} {d : ℕ} (h : Fit M D d s)
    (r : Trio x y z) {a} (ne : a ≠ k.axis) :
    Spread M D d (d+28) s (fun t =>
      Away s t a k.axis ∧
      ∃ (l : Line), l.axis = a ∧
      ∃ q A B, Preliminary t x y z l k q A B (M (d+8)) (M (d+9)) (M (d+28))) := by
  refine (h.signs r a k).bind (by omega) ?_
  rintro u hu ⟨o,l,rfl,q,sg⟩
  obtain ⟨A,B,ba,bb,ha,hb,g,g',ng⟩ := intervals (M.one _) r.xy sg
  refine (hu.trim_all (fun _ => l) (fun _ => rfl) A
    (fun i => (ba i).mono (M.mono (by omega))) ha).bind (by omega) ?_
  rintro v hv ⟨o',-,A',sa,wa,ha'⟩
  have vb (i) : Holds v i (probe k z q i) (B i) :=
    (hb i).keep (o' i _ (by rw [probe_axis]; exact ne.symm))
  refine (hv.trim_all (probe k z q) (probe_axis _ _ _) B
    (fun i => (bb i).mono (M.mono (by omega))) vb).map ?_
  rintro t ⟨o'',bd,B',sb,wb,hb'⟩
  refine ⟨fun i p pa pb => (o i p pa pb).trans ((o' i p pa).trans (o'' i p pb)),
    l,rfl,q,A',B', ⟨bd,fun i => (ha' i).keep (o'' i _ ne),hb',
      fun i => (ba i).sub (sa i), fun i => (bb i).sub (sb i),
      wa,fun i => (wb i).trans (one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))),
      ?_,(sb z).2.trans ng⟩⟩
  linarith only [g,g',(sa x).1,(sa y).2,(A' y).ok]

namespace Preliminary

variable {A B : Triple Span} {T V R : ℝ}
variable (p : Preliminary s x y z l k q A B T V R)
include p

lemma off {i} (hi : i ≠ z) : Holds s i k (B i) := by
  simpa [probe,hi] using p.hB i

lemma here : Holds s z (k.paired q) (B z) := by
  simpa [probe] using p.hB z

/-- Affine interpolation in the first coordinate through the two
non-distinguished slots. -/
lemma interpolate (r : Trio x y z) (ht : 0 < T) :
    ∃ L b : ℝ, |L| ≤ 2*T*T ∧
      ∀ i, i ≠ z → (B i).a - L*(A i).a = b := by
  let L := ((B x).a - (B y).a) / ((A x).a - (A y).a)
  have pos : 0 < (A x).a - (A y).a := (one_div_pos.mpr ht).trans_le p.gap
  refine ⟨L,(B x).a - L*(A x).a, ?_, ?_⟩
  · rw [show |L| = _ from abs_div ..,abs_of_pos pos]
    calc
      _ ≤ (2*T)/(1/T) :=
        div_le_div₀ (by positivity) (by
          rw [two_mul]
          exact (abs_sub _ _).trans (add_le_add (p.bB x).abs (p.bB y).abs))
          (by positivity) p.gap
      _ = _ := by field_simp
  · intro i hi
    rcases r.cases i with e|e|e
    · rw [e]
    · have eq : L*((A x).a - (A y).a) = (B x).a - (B y).a :=
        div_mul_cancel₀ _ pos.ne'
      rw [e]
      linarith
    · exact (hi e).elim

end Preliminary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan
