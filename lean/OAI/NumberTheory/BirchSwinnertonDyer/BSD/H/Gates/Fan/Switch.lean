module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan.Prep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Separate

@[expose] public section
noncomputable section

/-!
# Axis switch

Use the affine interpolation. If its value at z's first slope isn't too
negative, then z's second slope is below the interpolation by a good
margin. Lower slope bounds of x,y **transfer** to the line used for z.
Otherwise reverse the reference line so the interpolation is well on
the positive side; split z again for a new line.

End result: an affine separator of z from x,y. Bin once more on this
axis; this gives a two-axis certificate.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan

variable {W : Type} [CommRing W] [Shop W] {α : Type} [Fintype α]
variable {M : Clock W} {D : α → ℝ} {d : ℕ} {s : Scene W α}
variable {x y z : Slot} {l k : Line} {q : Bool} {A B : Triple Span}

lemma Fit.switch {T V R} (p : Preliminary s x y z l k q A B T V R)
    (f : Fit M D d s) (r : Trio x y z)
    (pt : 1 ≤ T) (fine : 1/V ≤ (1/T)/4) (et : T ≤ M d) (er : R ≤ M d) :
    Spread M D d (d+2) s (fun t =>
      (∀ i b, b ≠ k.axis → Keep s t i b) ∧
      ∃ (n : Line), n.axis = k.axis ∧
      ∃ (L c : ℝ), |L| ≤ 2*T*T ∧
        ∀ i, ∃ J : Span, J.bound (M (d+2)) ∧ Holds t i n J ∧
          (i = z → J.b - L*(A i).a + (1/T)/4 ≤ c) ∧
          (i ≠ z → c ≤ J.a - L*(A i).a)) := by
  have e : M d ≤ M (d+2) := M.mono (by omega)
  have bd (i) := (p.bB i).mono (et.trans e)
  have bb (i) := (p.bounded i).mono (er.trans e)
  have ht := zero_lt_one.trans_le pt
  obtain ⟨L,b,hL,fit⟩ := p.interpolate r ht
  rcases le_total (-((1/T)/2)) (b + L*(A z).a) with high|low
  · refine .pure f (by omega) ⟨fun _ _ _ => .refl,
      k.paired q,rfl,L,b,hL, fun i => ?_⟩
    by_cases hi : i = z
    · subst i
      exact ⟨B z,bd z,p.here,fun _ => by
          linarith [p.neg,one_div_pos.mpr ht],
        fun h => (h rfl).elim⟩
    · exact ⟨⟨(B i).a,_, (B i).ok.trans (bd i).2⟩,
        ⟨(bd i).1,le_rfl⟩,(p.off hi).paired (bb i) q,
        fun h => (hi h).elim, fun _ => (fit i hi).symm.le⟩
  · refine (f.negative z k.rev).map ?_
    rintro t ⟨e',-,q',vz⟩
    refine ⟨fun i a h => e' i a (.inr h), k.rev.paired q',rfl,
      -L,-b-(1/T)/4,by rwa [abs_neg], fun i => ?_⟩
    by_cases hi : i = z
    · subst i
      refine ⟨⟨-M (d+2), 0, neg_nonpos.mpr (M.nn _)⟩,
        ⟨le_rfl,M.nn _⟩,vz.mono le_rfl (neg_nonpos.mpr (one_div_nonneg.mpr (M.nn _))),
        fun _ => ?_, fun h => (h rfl).elim⟩
      dsimp; linarith only [low]
    · have u : _ ≤ (B i).b := (bd i).1.trans (B i).ok
      refine ⟨⟨-(B i).b,_,neg_le.mpr u⟩,
        ⟨neg_le_neg (bd i).2,le_rfl⟩,
        ((p.off hi).rev.paired (bb i) q').keep (e' i _ (.inl hi)),
        fun h => (hi h).elim,fun _ => ?_⟩
      dsimp
      have : (B i).b - (B i).a ≤ (1/T)/4 := (p.wB i).trans fine
      linarith only [this, fit i hi]

private lemma fine_clock (M : Clock W) (i) :
    1 / M (i+1) ≤ (1 / M i)/4 := by
  have e : M i * 4 ≤ M (i+1) :=
    (mul_le_mul_of_nonneg_left (le_trans (by norm_num) (M.huge _)) (M.nn _)).trans
      (M.step_mul (by omega))
  rw [div_div]
  exact one_div_le_one_div_of_le (mul_pos (M.pos i) (by norm_num)) e

private lemma error_clock {L h} (M : Clock W) (i)
    (hl : |L| ≤ 2*M i*M i) (hh : 1 / M i ≤ h) :
    (1+|L|)*(5/M (i+1)) ≤ (1 / M i)/4*h := by
  have hp := M.pos i
  have hp' := M.pos (i+1)
  calc
    _ ≤ (3*M i*M i)*(5/M (i+1)) := by
      gcongr
      linarith [one_le_pow₀ (n := 2) (M.one i)]
    _ ≤ (1 / M i)/4*(1 / M i) := by
      have b : 60*M i^4 ≤ M (i+1) := by
        calc
          _ ≤ M i^5 := by
            rw [pow_succ' _ 4]
            gcongr
            linarith [M.huge i]
          _ ≤ _ := M.step (by omega) (by decide)
      field_simp
      linarith only [b]
    _ ≤ _ := by gcongr

/-- Certificate for slot z. -/
def Certificate (s : Scene W α) (h T : ℝ) (z : Slot) (a b : Fin 7) :=
  ∃ (l n : Line), l.axis = a ∧ n.axis = b ∧
  ∃ A B : Triple Span,
    (∀ i, (A i).bound T) ∧ (∀ i, (B i).bound T) ∧
    (∀ i, Holds s i l (A i)) ∧ (∀ i, Holds s i n (B i)) ∧ Separates h T z A B

variable {a b : Fin 7} {h : ℝ}

omit [Shop W] [Fintype α] in
lemma Certificate.keep {T U} {s' : Scene W α}
    (c : Certificate s h T z a b) (p : 0 < T) (e : T ≤ U)
    (ka : ∀ i, Keep s s' i a) (kb : ∀ i, Keep s s' i b) :
    Certificate s' h U z a b := by
  obtain ⟨l,n,rfl,rfl,A,B,ba,bb,wa,wb,sep⟩ := c
  exact ⟨_,_,rfl,rfl,_,_,fun i => (ba i).mono e, fun i => (bb i).mono e,
    fun i => (wa i).keep (ka i),fun i => (wb i).keep (kb i),sep.mono p e⟩

theorem Fit.certificate (f : Fit M D d s) (z : Slot)
    (ne : a ≠ b) (hh : 1 / M d ≤ h) :
    Spread M D d (d+41) s (fun t =>
      Away s t a b ∧ Certificate t h (M (d+41)) z a b) := by
  obtain ⟨x,y,r⟩ := trio z
  refine (f.preliminary (k := ⟨b,default⟩) r ne).bind (by omega) ?_
  rintro u fu ⟨ku,l,rfl,q,A,B,p⟩
  refine (fu.switch p r (M.one _) (fine_clock M (d+8))
    (M.mono (by omega)) (M.mono (by omega))).bind (by omega) ?_
  rintro v fv ⟨kv,n,en,L,c,hl,g⟩
  change n.axis = b at en
  subst b
  choose C bc wc up low using g
  refine (fv.trim_all (fun _ => n) (fun _ => rfl) C
    (fun i => (bc i).mono (M.mono (by omega))) wc).map ?_
  rintro t ⟨kt,-,E,sub,wd,wt⟩
  refine ⟨fun i j ja jb => (ku i j ja jb).trans ((kv i j jb).trans (kt i j jb)),
    l,n,rfl,rfl,A,E,
    fun i => (p.bA i).mono (M.mono (by omega)),
    fun i => ((bc i).sub (sub i)).mono (M.mono (by omega)),
    fun i => (p.hA i).keep ((kv i _ ne).trans (kt i _ ne)),
    wt, ?_⟩
  refine Separates.mono ?_ (M.pos (d+9)) (M.mono (by omega))
  have err := error_clock M (d+8) hl
    ((one_div_le_one_div_of_le (M.pos d) (M.mono (by omega))).trans hh)
  refine separates_of_gap
    (div_pos (one_div_pos.mpr (M.pos _)) (by norm_num)) err p.wA
    (fun i => (wd i).trans (one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))))
    (fun i hi => ?_)
  linarith only [up z rfl,low i hi,(sub i).1,(sub z).2,(E z).ok]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan
