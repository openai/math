module

public import OAI.NumberTheory.Langlands.BlochKato.Section.IntFam.Pouch

/-!
# Fractional family's lengths, translations and scalar families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal

namespace IntFam.Pouch
variable {D : DivSys} {A : IntFam D}

def tick (w : Width) (u v : A.Pouch) (p : D.pr) :=
  A.ell (w + D.deg p) (u.box p) (v.box p)

def bill (w : Width) (u v : A.Pouch) := ⨆ p, tick w u v p

variable (w : Width)

lemma tick_refine (u v : A.Pouch) {p q} (h : p ≤ q) :
    tick w u v p =
      A.ell (w + D.deg q) (A.cut (q-p) (u.box p)) (v.box q) := by
  have e : w + D.deg q - D.deg ((q-p : D.pr) : D) = w + D.deg p := by
    simp
    abel
  rw [tick,← e,← A.ell_cut _ (sub_nonneg.mpr h),u.lock h,v.lock h, Gap.inf_diag]

lemma tick_mono (u v : A.Pouch) : Monotone (tick w u v) := by
  intro p q h
  rw [tick_refine w u v h, u.lock h]
  exact (A.ell _).mono_left inf_le_left

lemma bill_put (p) (x : A) (v : A.Pouch) :
    bill w (put p x) v = A.ell (w + D.deg p) x (v.box p) := by
  suffices bill w (put p x) v = tick w (put p x) v p by rwa [tick,box_put] at this
  refine le_antisymm (iSup_le fun q => ?_) (le_iSup _ _)
  obtain ⟨r,rp,rq⟩ := exists_ge_ge p q
  apply (tick_mono _ _ _ rq).trans
  rw [tick_refine _ _ _ rp,tick,box_put,put_box rp]


lemma bill_lower {ι : Type} {u : ι → A.Pouch} (h : Directed (· ≤ ·) u) (v) :
    bill w (⨆ i, u i) v = ⨆ i, bill w (u i) v := by
  unfold bill tick
  simp_rw [sup_box h]
  conv_rhs => rw [iSup_comm]
  refine iSup_congr fun p => A.lower _ (h.mono_comp _ (mono p)) _

lemma bill_sup (u v : A.Pouch) : bill w (u ⊔ v) v = bill w u v := by
  rw [sup_pair,bill_lower w (pair_dir u v)]
  refine iSup_congr fun p => ?_
  rw [tick,trunc,trunc,←(gc p).l_sup,bill_put,Gap.sup]

def gap : Gap A.Pouch where
  run := bill w
  zero {u v} h := nonpos_iff_eq_zero.mp (iSup_le fun p => ((A.ell _).zero (h p)).le)
  add h k := by
    unfold bill
    rw [ENNReal.iSup_add_iSup]
    · exact iSup_congr fun p => (A.ell _).add (h p) (k p)
    · intro p q
      obtain ⟨r,rp,rq⟩ := exists_ge_ge p q
      exact ⟨r, add_le_add (tick_mono _ _ _ rp) (tick_mono _ _ _ rq)⟩
  sup := bill_sup w
  inf u v := iSup_congr fun p => by rw [tick,tick,inf_box,Gap.inf]


def roll (t : D.pr) (u : A.Pouch) : A.Pouch where
  box p := u.box (p+t)
  compat {p q} h := by
    simpa using u.compat (show p+t ≤ q+t by gcongr)

def shift (t : D.pr) : A.Pouch ≃o A.Pouch where
  toFun := roll t
  invFun := roll (-t)
  left_inv u := by ext; simp [roll]
  right_inv u := by ext; simp [roll]
  map_rel_iff' {u v} := by
    change (∀ p, u.box (p+t) ≤ v.box (p+t)) ↔ _
    refine ⟨fun h p => ?_, fun h p => h _⟩
    simpa using h (p - t)

def scalar (d : D) : A.Pouch where
  box p := A.scalar (0 ⊔ (p + d))
  compat {p q} h := by
    have k := sub_nonneg.mpr h
    have ct : A.cut (q-p) ⊤ = A.scalar ((q:D)-p) := by
      simpa [A.scalar_zero] using A.cut_scalar k (d := 0) le_rfl
    apply (Function.LeftInverse.injective (A.uncut_cut k))
    rw [A.cut_uncut k,ct, A.cut_scalar k le_sup_left,
      ←A.scalar_sup le_sup_left (show (0:D) ≤ q-p from k)]
    congr 1
    rw [add_sup, add_zero, sup_assoc, sup_comm (↑q + d), ← sup_assoc, sup_eq_right.mpr (show (0:D) ≤ q-p from k)]
    congr 1
    simp
    abel

lemma put_scalar {d : D} (hd : 0 ≤ d) :
    put 0 (A.scalar d) = scalar d := by
  refine big_eq 0 fun p hp => ?_
  rw [put_box hp,sub_zero,A.cut_scalar hp hd]
  exact congrArg A.scalar (sup_eq_right.mpr (add_nonneg hp hd)).symm

lemma gap_put (x y : A) :
    gap w (put 0 x) (put 0 y) = A.ell w x y := by
  change bill _ _ _ = _
  simp [bill_put]

lemma gap_upper : (gap w (A := A)).Upper := by
  intro ι v h u
  change bill _ _ _ = ⨆ i, bill _ _ _
  unfold bill tick
  conv_rhs => rw [iSup_comm]
  refine iSup_congr fun p => ?_
  have dir : Directed (· ≥ ·) (fun i => (v i).box p) :=
    fun i j => (h i j).imp fun _ e => ⟨e.1 p,e.2 p⟩
  rw [show (⨅ i, v i).box p = ⨅ i, (v i).box p from (gc p).u_iInf]
  exact A.upper _ dir _

lemma gap_roll (t : D.pr) (u v : A.Pouch) :
    gap w (roll t u) (roll t v) = gap (w-D.deg t) u v := by
  change bill _ _ _ = bill _ _ _
  unfold bill tick
  conv_rhs => rw [← (Equiv.addRight t).iSup_comp]
  exact iSup_congr fun p => by simp [roll]

variable (A) in
def fraction : Fam D where
  carrier := A.Pouch
  ell := gap
  lower w _ _ := bill_lower w
  upper := gap_upper
  reflect {u v} h p := by
    refine A.reflect fun w => ?_
    have hp : tick (w-D.deg p) u v p ≤ 0 := (le_iSup (fun p' => tick _ u v p') p).trans (h _).le
    simpa [tick] using hp
  cut := shift
  cut_zero u := by ext; simp [shift,roll]
  cut_add t s u := by ext; simp [shift,roll,add_assoc]
  cut_le {t} h u p := by
    have e := u.compat (show p ≤ p+t from le_add_of_nonneg_right h)
    rw [add_sub_cancel_left] at e
    rw [←e]
    exact (A.cut_gc h _ _).mp (A.cut_le h _)
  ell_cut := gap_roll
  scalar := scalar
  cut_scalar p d := by ext; simp [scalar,shift,roll,add_assoc]
  scalar_sup d e := by
    ext p
    rw [inf_box]
    simp only [scalar]
    rw [add_sup,← A.scalar_sup le_sup_left le_sup_left]
    congr 1
    rw [← sup_assoc _ 0, sup_eq_left.mpr le_sup_left,sup_assoc]
  exhaust := by
    refine top_unique fun p => le_trans ?_ (le_iSup (fun p : D.pr => (scalar p : A.Pouch)) (-p) p)
    simp [scalar,A.scalar_zero]
  free_rank w := by
    rw [← put_scalar le_rfl, ← (gc (A := A) 0).l_bot,gap_put,A.scalar_zero]
    exact A.free_rank w

variable (A) in
def inject : Hull A (fraction A) where
  inc := OrderEmbedding.ofMapLEIff (put 0) (fun _ _ => le_put)
  scalar := put_scalar
  ell := gap_put
  range {u} h := by
    have k : u ≤ (scalar 0 : A.Pouch) := h
    rw [← put_scalar le_rfl,A.scalar_zero] at k
    exact ⟨_,put_range k⟩
  cut {p} hp x := by
    change put 0 _ = roll p _
    refine big_eq 0 fun q hq => ?_
    change _ = (put 0 x).box (q+p)
    rw [put_box hq,put_box (add_nonneg hq hp),sub_zero,sub_zero,A.cut_add hq hp]

end IntFam.Pouch

lemma hulls_full : HasHulls :=
  fun A => ⟨_,⟨IntFam.Pouch.inject A⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Section
