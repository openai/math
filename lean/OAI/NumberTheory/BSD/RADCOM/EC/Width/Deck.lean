module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.DeckTheta
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pull
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lower

/-!
# Deck laws for widths

At width n² times a standard width, an action of n-torsion,
independent of n. Functoriality with width pullbacks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
  {ι κ : Type} (c : ι → Color)

@[simp] theorem deck_zero (W : HMat ι) (s : (E.powX A c).Fn) : E.deck I c W 0 s = s :=
  Line.shift_zero ..

@[simp] theorem deck_zero_width (t : pt A ⟶ E.powX A c) (s : (E.powX A c).Fn) :
    E.deck I c 0 t s = (translate t).comap s := by simp [deck]

theorem deck_injective (W : HMat ι) (t : pt A ⟶ E.powX A c) :
    Function.Injective (E.deck I c W t) :=
  Line.shift_injective ..

variable [CubeLaw] {c} {d : κ → Color} {W V : HMat ι} {g : Prop}
  {n : ℕ} {t u : pt A ⟶ E.powX A c}

theorem ready_lower (hn : 0 < n) (h : (W.lower n).Standard g c) :
    (E.width I c W - (E.width I c (W.lower n)).pull (n • 𝟙 _)).Ready 0 :=
  by simpa only [W.sq_lower hn] using E.ready_width_nsmul I h n

theorem deck_eq (hn : 0 < n) (h : (W.lower n).Standard g c) (ht : n • t = 0) :
    E.deck I c W t =
      (E.width I c W).shift ((E.width I c (W.lower n)).pull (n • 𝟙 _)) t := by
  obtain ⟨k,rfl⟩ := addOrderOf_dvd_of_nsmul_eq_zero ht
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have ho : 0 < addOrderOf t := Nat.pos_of_mul_pos_right hn
  rw [HMat.lower_mul] at h ⊢
  exact (E.ready_lower I ho (h.raise hk)).shift_levels
    (E.ready_lower I hk h) (addOrderOf_nsmul_eq_zero _)

theorem deck_mem (hn : 0 < n) (h : (W.lower n).Standard g c) (ht : n • t = 0)
    {s} (hs : s ∈ (E.width I c W).sects) :
    E.deck I c W t s ∈ (E.width I c W).sects := by
  rw [E.deck_eq I hn h ht]
  exact (E.ready_lower I hn h).shift_mem (Line.pull_nsmul_translate _ ht) hs

theorem deck_add (hn : 0 < n) (h : (W.lower n).Standard g c)
    (ht : n • t = 0) (hu : n • u = 0) (s : (E.powX A c).Fn) :
    E.deck I c W (t+u) s = E.deck I c W t (E.deck I c W u s) := by
  have ha : n • (t+u) = 0 := by rw [smul_add, ht, hu, add_zero]
  rw [E.deck_eq I hn h ha, E.deck_eq I hn h ht, E.deck_eq I hn h hu, Line.shift_add]

theorem deck_mul (hn : 0 < n) (h : (W.lower n).Standard g c)
    (k : (V.lower n).Standard g c) (ht : n • t = 0) (s s' : (E.powX A c).Fn) :
    E.deck I c (W+V) t (s*s') = E.deck I c W t s * E.deck I c V t s' := by
  have ha : ((W+V).lower n).Standard g c := by rw [HMat.lower_add]; exact h.add k
  rw [E.deck_eq I hn ha ht, E.deck_eq I hn h ht, E.deck_eq I hn k ht,
      HMat.lower_add, E.width_add I (k.raise hn), E.width_add I k, Line.pull_add]
  exact (E.ready_lower I hn h).shift_mul (E.ready_lower I hn k) ..

theorem deck_pow (hn : 0 < n) (h : (W.lower n).Standard g c)
    (ht : n • t = 0) (s : (E.powX A c).Fn) (k : ℕ) :
    E.deck I c (k • W) t (s ^ k) = E.deck I c W t s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((k • W).lower n).Standard g c := by rw [HMat.lower_nsmul]; exact h.nsmul _
    rw [succ_nsmul, pow_succ, E.deck_mul I hn hk h ht, ih, pow_succ]

theorem extend_deck {B : Type} [CommRing B] [E.Smooth B]
    (hn : 0 < n) (h : (W.lower n).Standard g c) (ht : n • t = 0)
    (φ : A →+* B) (s : (E.powX A c).Fn) :
    (E.powX A c).extend φ (E.deck I c W t s) =
      E.deck (I.map φ) c W (t.base φ) ((E.powX A c).extend φ s) := by
  have hb : n • t.base φ = 0 := by rw [← Hom.base_nsmul, ht, Hom.base_zero]
  rw [E.deck_eq I hn h ht, E.deck_eq (I.map φ) hn h hb,
      (E.ready_lower I hn h).extend_shift, Line.base_pull, Hom.base_nsmul,
      base_width, base_width]
  rfl

theorem deck_indep (J : OptI A)
    (hn : 0 < n) (h : (W.lower n).Standard False c) (ht : n • t = 0) :
    E.deck I c W t = E.deck J c W t := by
  rw [E.deck_eq I hn h ht, E.deck_eq J hn h ht,
      E.width_indep I J h.integral, E.width_indep I J (h.raise hn).integral]

/-- Deck intertwines linear substitutions, at doubled lower width. -/
theorem widthPull_deck (hn : 0 < n) (h : (W.lower n).Doubled I.isSome c)
    {B : QMat ι κ} (hb : B.Integral I.isSome c d)
    {t : pt A ⟶ E.powX A d} (ht : n • t = 0) (s : (E.powX A c).Fn) :
    E.widthPull I c d W B (E.deck I c W (t ≫ E.lin I c d B) s) =
      E.deck I d (W.pull B) t (E.widthPull I c d W B s) := by
  have ht' : n • (t ≫ E.lin I c d B) = 0 := by
    rw [← (E.lin_additive ..).nsmul_comp, ht, (E.lin_additive ..).zero_comp]
  have hk : ((W.pull B).lower n).Standard I.isSome d := by
    rw [HMat.lower_pull]
    exact (h.pull hb).standard
  rw [E.deck_eq I hn h.standard ht', E.deck_eq I hn hk ht]
  exact (E.ready_lower I hn hk).cpull_shift_nsmul
    (E.ready_lower I hn h.standard) (E.lin_additive ..)
    (by rw [HMat.lower_pull]; exact E.ready_lin I h hb) ht s

/-- Along multiplication by m, downstairs deck action of n-torsion
and upstairs deck action of nm-torsion intertwine. -/
theorem widthPullN_deck_mul {m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (h : (W.lower n).Standard g c)
    (ht : (n*m) • t = 0) (s : (E.powX A c).Fn) :
    E.widthPullN I c W m (E.deck I c W (m • t) s) =
      E.deck I c (m^2 • W) t (E.widthPullN I c W m s) := by
  have hp := Nat.mul_pos hn hm
  have e : (m^2 • W).lower (n*m) = W.lower n := by
    rw [mul_comm, HMat.lower_mul, W.lower_sq hm]
  have hk : ((m^2 • W).lower (n*m)).Standard g c := e.symm ▸ h
  let f := m • 𝟙 (E.powX A c)
  have ht' : n • (t ≫ f) = 0 := by
    simpa [f, mul_smul] using ht
  rw [show m • t = t ≫ f by simp [f],
      E.deck_eq I hn h ht', E.deck_eq I hp hk ht]
  have hb :
      (E.width I c ((m^2 • W).lower (n*m))).pull ((n*m) • 𝟙 _) =
      ((E.width I c (W.lower n)).pull (n • 𝟙 _)).pull f := by
    rw [e, ← Line.pull_comp, Hom.comp_nsmul, Category.comp_id, mul_smul]
  exact (E.ready_lower I hp hk).cpull_shift (E.ready_lower I hn h)
    (show f.Additive from .nsmul .id _)
    (by rw [hb, sub_self]; exact .zero)
    (by rw [hb, sub_self]; simp) s

theorem deck_widthPullN (hn : 0 < n) (h : W.Standard g c)
    (ht : n • t = 0) (s : (E.powX A c).Fn) :
    E.deck I c (n^2 • W) t (E.widthPullN I c W n s) =
      E.widthPullN I c W n s := by
  have hk : ((n^2 • W).lower n).Standard g c := by rw [W.lower_sq hn]; exact h
  rw [E.deck_eq I hn hk ht, W.lower_sq hn]
  exact Line.shift_cpull_nsmul ht s

theorem widthPullN_deck (hn : 0 < n) (h : (W.lower n).Standard g c)
    (ht : n • t = 0) (m : ℕ) (s : (E.powX A c).Fn) :
    E.widthPullN I c W m (E.deck I c W (m • t) s) =
      E.deck I c (m^2 • W) t (E.widthPullN I c W m s) := by
  let f := m • 𝟙 (E.powX A c)
  have hf : f.Additive := .nsmul .id _
  have ht' : n • (t ≫ f) = 0 := by rw [← hf.nsmul_comp, ht, hf.zero_comp]
  have hk : ((m^2 • W).lower n).Standard g c := by
    rw [HMat.lower_nsmul]; exact h.nsmul _
  rw [show m • t = t ≫ f by simp [f],
      E.deck_eq I hn h ht', E.deck_eq I hn hk ht]
  exact (E.ready_lower I hn hk).cpull_shift_nsmul (E.ready_lower I hn h) hf
    (by rw [HMat.lower_nsmul]; exact E.ready_width_nsmul I h m) ht s

/-- Intertwining width deck and ordinary unary theta deck
under row substitution, for degree divisible by twice n². -/
theorem row_thetaDeck (hn : 0 < n) (ht : n • t = 0)
    {a : Color} {v : QRow ι} (hv : v.Integral I.isSome (fun _ => a) c)
    {k : ℕ} (hk : 2 * n^2 ∣ k) (s : ((a.curve E).X A).Fn) :
    (k • (a.curve E).theta A).cpull (E.row I a c v) (E.width I c (k • v.sq)) 0
      ((a.curve E).thetaDeck k (t ≫ E.row I a c v) s) =
    E.deck I c (k • v.sq) t
      ((k • (a.curve E).theta A).cpull (E.row I a c v) (E.width I c (k • v.sq)) 0 s) := by
  rw [mul_comm] at hk
  obtain ⟨m, hk⟩ := hk
  rw [mul_assoc] at hk
  let j := 2*m
  change k = n^2 * j at hk
  have e : (k • v.sq).lower n = j • v.sq := by
    rw [hk, mul_smul, HMat.lower_sq _ hn]
  have hw : ((k • v.sq).lower n).Standard I.isSome c := by
    rw [e, show j = m * 2 by exact mul_comm .., mul_smul]
    exact hv.sq.doubled.standard.nsmul _
  subst k
  have hf := E.row_additive I a c v
  have ht' : n • (t ≫ E.row I a c v) = 0 := by rw [← hf.nsmul_comp, ht, hf.zero_comp]
  rw [(a.curve E).thetaDeck_eq hn ht', E.deck_eq I hn hw ht]
  exact (E.ready_lower I hn hw).cpull_shift_nsmul
    ((a.curve E).ready_theta_deg _ _) hf
    (by rw [e]; exact E.ready_row I hv (even_two_mul _)) ht s

omit [CubeLaw] in
private theorem comap_shift {X Y : Space A}
    [Space.Group X] [Space.Group Y] [X.ProperConnected]
    {L M : Line X} {P Q : Line Y} {f : X ⟶ Y}
    (hf : f.Additive)
    (h : (L - M.pull (n • 𝟙 _)).Ready 0)
    (k : (P - Q.pull (n • 𝟙 _)).Ready 0)
    (hl : P.pull f = L) (hm : Q.pull f = M)
    {t : pt A ⟶ X} (ht : n • t = 0) (s : Y.Fn) :
    f.comap (P.shift (Q.pull (n • 𝟙 _)) (t ≫ f) s) =
      L.shift (M.pull (n • 𝟙 _)) t (f.comap s) := by
  subst L M
  have hr : (Q.pull f - Q.pull f).Ready 0 := by rw [sub_self]; exact .zero
  simpa only [Line.cpull_pull] using h.cpull_shift_nsmul k hf hr ht s

theorem axis_thetaDeck (hn : 0 < n) (ht : n • t = 0)
    (i : ι) {k : ℕ} (hk : n^2 ∣ k) (s : (((c i).curve E).X A).Fn) :
    (E.axis A c i).comap (((c i).curve E).thetaDeck k (t ≫ E.axis A c i) s) =
      E.deck I c (k • HMat.diagId {i}) t ((E.axis A c i).comap s) := by
  obtain ⟨m,rfl⟩ := hk
  have hd : (HMat.diagId {i}).Standard False c := .diagId _
  have hw : (((n^2 * m) • HMat.diagId {i}).lower n).Standard False c := by
    rw [mul_smul, HMat.lower_sq _ hn]
    exact hd.nsmul _
  have hf := E.axis_additive A c i
  have ht' : n • (t ≫ E.axis A c i) = 0 := by rw [← hf.nsmul_comp, ht, hf.zero_comp]
  have hl (j : ℕ) : (j • ((c i).curve E).theta A).pull (E.axis A c i) =
      E.width I c (j • HMat.diagId {i}) := by
    rw [Line.pull_nsmul, E.width_nsmul I hd, width_diagId_singleton]; rfl
  rw [((c i).curve E).thetaDeck_eq hn ht', E.deck_eq I hn hw ht]
  exact comap_shift hf (E.ready_lower I hn hw) (((c i).curve E).ready_theta_deg _ _)
    (hl _) (by rw [mul_smul, HMat.lower_sq _ hn, hl]) ht s

theorem deck_congr (hn : 0 < n) (h : (W.lower n).Standard g c)
    {s : Finset ι} (hs : W.On s) (ht : n • t = 0) (hu : n • u = 0)
    (he : ∀ i ∈ s, t ≫ E.axis A c i = u ≫ E.axis A c i)
    {v} (hv : v ∈ (E.width I c W).sects) :
    E.deck I c W t v = E.deck I c W u v := by
  let f := E.lin I c c (QMat.diagId s)
  have hf : f.Additive := E.lin_additive ..
  have hs' : (W.lower n).On s := hs.smul _
  have hp (r) (hr : n • r = 0) :
      f.comap (E.deck I c W (r ≫ f) v) = E.deck I c W r v := by
    have hr' : n • (r ≫ f) = 0 := by rw [← hf.nsmul_comp, hr, hf.zero_comp]
    have e : f.comap v = v := E.width_sect_diagId I c hs hv
    have hl (V : HMat ι) (hV : V.On s) : (E.width I c V).pull f = E.width I c V := by
      unfold f; rw [pull_width_diagId, hV.pull_diagId]
    have hw := E.ready_lower I hn h
    rw [E.deck_eq I hn h hr', E.deck_eq I hn h hr, comap_shift hf hw hw
        (hl _ hs) (hl _ hs') hr, e]
  have e : t ≫ f = u ≫ f := by
    unfold f
    rw [lin_diagId, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (axes_ext fun i : s => he i i.property)
  rw [← hp _ ht, ← hp _ hu, e]

end OAI.NumberTheory.BSD.RADCOM.Curve
