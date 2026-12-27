module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Make

/-!
# Analytic part of a jump

Take a tray of frames for the active action. Its flight is an
analytic letter with certificate.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
open Cal Glide H.Row Filter _root_.Topology Topology Common.TruncPath RS

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
    (b : Batch B t a) (T : Tile)

/-- Bundle slot (internal and external). -/
abbrev Pack := T.bundle b.I

@[expose] def liftMain (i : ℕ) : Equiv.Perm (T.mail b.I) →* Equiv.Perm (Pack b T i) where
  toFun e := T.button (solo e) i
  map_one' := rfl
  map_mul' := by intros; rfl

@[expose] def targetWidth (j : ℕ) (c : Bool) (i : ℕ) :=
  bif c then 2 * T.q j i else T.q j i

lemma fits_target (j c) : Fits T j (targetWidth T j c) := by
  intro i; cases c <;> simp [targetWidth]; omega

private lemma le_target (j c i) : T.q j i ≤ targetWidth T j c i := by
  cases c <;> simp [targetWidth]; omega

variable {b T} (W : Lab b T) (s : b.J)

@[expose] def active : Castline W.S (Pack b T) :=
  fun i => (liftMain b T i).comp (W.rig.single s)

private lemma walking (γ) :
    singleDeck b T s γ = W.rig.single s (W.S.mon γ) :=
  (W.rig.single_walk ..).symm

private def pairing (k : Kit (Univ t.base) (Loop t.base) Bool) : Pair b T where
  s := s
  K := W.S.mon.ker
  ker := by
    intro γ h
    rw [MonoidHom.mem_ker,W.walking,MonoidHom.mem_ker.mp h,map_one]
  fill := W.S.bowl
  kit := k
  σ := W.rad
  small := W.shrunk

variable {W s} (u : Tray (W.active s)) {j : ℕ}

open scoped Classical in
private lemma sends
    {k : Kit (Univ t.base) (Loop t.base) Bool} {δ ε : ℕ → ℂ}
    (hd : Tendsto δ spine.u (𝓝 0)) (he : Tendsto ε spine.u (𝓝 0))
    {x y : ℕ → Univ t.base} (h : W.Trip x y)
    (ht : ∀ᶠ i in spine.u,
      Pitched W.rad (W.rad*W.rad) (k.map false) (x i) (δ i) ∧
      Pitched W.rad (W.rad*W.rad) (k.map true) (y i) (ε i))
    {M : ℕ → ℕ}
    {A : Op (Cage (Pack b T) M) (T.board b.I j)}
    (hA : ∀ i, A i = mid (u.P i) (M i) (T.q j i) (x i) (y i) W.scale) :
    (W.pairing s k).Sends A := by
  obtain ⟨D,hD,dp⟩ := W.S.divisor W.S.dyes_finite
  refine ⟨D,fun i => Sum.elim (fun _ => δ i) (fun _ => ε i),hD,?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    rintro (_|_)
    · exact hd
    exact he
  filter_upwards [ht,h.ne] with i hi hn
  rw [hA]
  have e : (fun l => (W.pairing s k).frame l i) =
      (fun l => W.active s i (W.S.mon (Sum.elim id id l).out)) := by
    apply funext
    intro l
    exact congrArg (liftMain b T i) (W.walking s (Sum.elim id id l).out)
  rw [e]
  exact remits _ _ _ _ _ (u.clean i) W.scale_ne hn dp
    (fun l => hi.1.fun_comp (fun z => W.S.bowl.proj (l.out • z)))
    (fun l => hi.2.fun_comp (fun z => W.S.bowl.proj (l.out • z)))

variable (r : W.Ray) {C : ℝ} {c : Bool} {x y : Desk b} {P Q : Pier B t}

private lemma tends (h : W.Ready P Q) :
    Gap W.rad (r.site P) (r.site Q) ∧
      Tendsto (r.sit P) spine.u (𝓝 (r.site P)) ∧ Tendsto (r.sit Q) spine.u (𝓝 (r.site Q)) :=
  ⟨h.ferry.gap _ r.high, (h.ferry.left _ r.high).tendsto.comp r.tendsto,
    (h.ferry.right _ r.high).tendsto.comp r.tendsto⟩

lemma Ready.trip (h : W.Ready P Q) : W.Trip (r.sit P) (r.sit Q) := by
  obtain ⟨hg,hx,hy⟩ := tends r h
  exact trip_of_tendsto hg hx hy

private lemma leap (c : Bool) (hc : 32 ≤ C) (h : W.Ready (x s) (y s))
    (he : ∀ i, i ≠ s → x i = y i) :
    Leap b T j W.rad (C*W.D) (r.pos x) (r.pos y)
      (u.flight (targetWidth T j c) (T.q j) (r.sit (x s)) (r.sit (y s))) := by
  obtain ⟨hg,hx,hy⟩ := tends r h
  obtain ⟨k,hl,hr,δ,ε,hδ,hε,ht⟩ := hg.tent W.rad_pos hx hy
  have tr := h.trip r
  have hm := fits_target T j c
  obtain ⟨A,B,D,ha,hb,hd,hA,hfac⟩ := tr.factors u hm
  have hc' : 2 ≤ C*W.D := by nlinarith [W.one]
  have cost : 24*W.air j ≤ C*W.D*(T.k*T.d j) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (W.air_pos j).le
  refine ⟨W.pairing s k,targetWidth T j c,A,B,D,le_rfl,⟨hl,hr,fun i hi =>
      congrArg r.site (he i hi)⟩,
    fun i => (T.q_pos _ i).trans_le (le_target ..), ?_,
    ha.mono cost,hd.mono cost,hb,sends u hδ hε tr ht hA,hfac⟩
  exact Eventually.of_forall fun i => ⟨le_target ..,
    le_trans (by exact_mod_cast hm i)
      (mul_le_mul_of_nonneg_right hc' (by positivity))⟩

private lemma whisper (h : Jump true P Q) :
    Whisper (u.flight (targetWidth T j true) (T.q j) (r.sit P) (r.sit Q)) 1 := by
  cases h with
  | town h => exact u.cold T j h

theorem sound (hc : 32 ≤ C)
    (hj : Jump c (x s) (y s)) (he : ∀ i, i ≠ s → x i = y i)
    (h : W.Ready (x s) (y s)) :
    W.Sound j C r c x y 0
      (u.flight (targetWidth T j c) (T.q j) (r.sit (x s)) (r.sit (y s))) where
  cert := ⟨1,by push_cast; nlinarith [W.one], .leap (leap u r c hc h he)⟩
  cold e := by
    subst c
    rw [write_zero,T.sticker_one]
    exact whisper u r hj
  hot e := by
    subst c
    have cost := mul_le_mul_of_nonneg_right hc (W.air_pos j).le
    obtain ⟨hf,hr⟩ := (h.trip r).hot u j
    exact ⟨hf.mono cost,u.hot _ _ _,rfl,hr.mono cost⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
