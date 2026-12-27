module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Pen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Lock

/-!
# Making an arithmetic word

`Made` is compositional.
Heat exponent and cost units fixed per Lab. Upper bounds below
given in those units, adding exactly on products.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Sample H.Row Filter Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  {b : Batch B t a} {T : Tile}

namespace Lab
variable {W : Lab b T}

abbrev Ray.pin (r : W.Ray) (j : ℕ) (x : Desk b) := T.pin j (solo (r.tag x))

variable (W)

/-- Success for one analytic word. -/
structure Sound (j : ℕ) (C : ℝ) (r : W.Ray) (c : Bool) (x y : Desk b) (f : Pennon b)
    (M : EndOp b T j) : Prop where
  cert : ∃ n : ℕ, n ≤ C * W.D ∧
    Cert b T j W.rad (C * W.D) c (r.pos x) (r.pos y) M n
  cold : c = true → Whisper M (T.sticker j (writeShear T f)).mat
  hot : c = false →
    spine.Cost M (C * W.air j) ∧
    ∃ U : EndChange b T j, U.mat = M ∧ spine.Cost U.inv (C * W.air j)

/-- We can make this transition (cold or hot) with target,
at given expense. -/
@[expose] def Made (j : ℕ) (C : ℝ) (c : Bool) (x y : Desk b) (f : Pennon b) : Prop :=
  ∃ G : StripOp b T j, Affordable spine W.K G (C * W.ink j) ∧
    ∀ r : W.Ray, ∃ M : EndOp b T j, W.Sound j C r c x y f M ∧
      r.Snap j C (r.pin j y) (r.pin j x) G M

variable {W} {j : ℕ} {C D : ℝ} {r : W.Ray} {c : Bool} {x y z : Desk b}
  {f g : Pennon b} {M N : EndOp b T j}

lemma Sound.trans (h : W.Sound j C r c x y f M) (k : W.Sound j D r c y z g N)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    W.Sound j (D+C) r c x z (g+f) (N ◆ M) where
  cert := by
    obtain ⟨n,hn,h⟩ := h.cert
    obtain ⟨m,hm,k⟩ := k.cert
    exact ⟨n+m,by rw [Nat.cast_add, add_mul, add_comm]; exact add_le_add hm hn,
      (h.mono le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hd) W.big.le)).trans
        (k.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) W.big.le))⟩
  cold e := by
    rw [write_add,T.sticker_mul]
    exact (k.cold e).mm (h.cold e) (Place.Cost.perm _) (Place.Cost.perm _)
  hot e := by
    obtain ⟨h,U,rfl,hU⟩ := h.hot e
    obtain ⟨k,V,rfl,hV⟩ := k.hot e
    rw [add_mul]
    exact ⟨k.mm h, V.mul U,rfl, (hU.mm hV).mono (by linarith)⟩

lemma Made.trans (h : W.Made j C c x y f) (k : W.Made j D c y z g)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    W.Made j (D+C) c x z (g+f) := by
  obtain ⟨G,hG,h⟩ := h
  obtain ⟨H,hH,k⟩ := k
  refine ⟨H ◆ G, by rw [add_mul]; exact hH.mm hG, fun r => ?_⟩
  obtain ⟨M,hM,h⟩ := h r
  obtain ⟨N,hN,k⟩ := k r
  exact ⟨N ◆ M,hM.trans hN hc hd,k.mm h⟩

lemma Made.one : W.Made j 0 c x x 0 := by
  refine ⟨1,by rw [zero_mul]; exact .one, fun r => ⟨1,?_,.one⟩⟩
  constructor
  · exact ⟨0,by simp,.one _⟩
  · intro _
    rw [write_zero,T.sticker_one]
    exact .self _
  · intro _
    rw [zero_mul]
    exact ⟨Place.Cost.one,BasisChange.refl _,rfl,Place.Cost.one⟩

lemma Made.write (hc : 3 ≤ C) (hf : Nib b C f)
    (hw : ∀ g ∈ W.U, b.auxGal g * f.map (Int.castRingHom ℤ_[2]) =
      f.map (Int.castRingHom ℤ_[2])) (γ) :
    W.Made j C true (deskLoop b γ) (deskLoop b γ) (b.M γ * f) := by
  have hc' : 0 ≤ C := by linarith
  refine ⟨_, (Affordable.perm (T.pin j (writeShear T (b.M γ * f)))).mono
    (mul_nonneg hc' (W.ink_pos j).le), fun r => ?_⟩
  have he := le_mul_of_one_le_right hc' W.one
  refine ⟨_,⟨⟨3, by exact_mod_cast hc.trans he, write_cert _ _ _ (hf.mono he)⟩,
    fun _ => .self _, by simp⟩, Ray.Snap.mono (.perm ?_) hc'⟩
  have h := congrArg (fun s => (T.sticker j s).mat)
    (r.commute_write γ (hw _ r.mem)).eq.symm
  simp only [Tile.sticker_mul] at h
  exact h

end Lab

/-- Single-letter fabrication statement. -/
@[expose] def CanJump : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ {B : Latch} {t : Tip B.U} {a : Arc t.base B.one} {b : Batch B t a} {T : Tile}
      (W : Lab b T) (j : ℕ) {c : Bool} {x y : Desk b} (i : b.J),
      Jump c (x i) (y i) →
      (∀ k, k ≠ i → x k = y k) →
      W.Ready (x i) (y i) →
      W.Made j C c x y 0

lemma CanJump.compile (h : CanJump) {c : Bool} {x y : Desk b} {f : Pennon b}
    (w : Recipe b c x y f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L in course b, ∀ j, L.2.Made j C c x y f := by
  induction w with
  | one => exact ⟨0,le_rfl,Eventually.of_forall fun _ _ => .one⟩
  | trans _ _ h k =>
    obtain ⟨C,hc,h⟩ := h
    obtain ⟨D,hd,k⟩ := k
    exact ⟨_, add_nonneg hd hc,(h.and k).mono fun _ h j => (h.1 j).trans (h.2 j) hc hd⟩
  | jump i e k =>
    obtain ⟨C,hc,h⟩ := h
    exact ⟨_,hc,(course_jump b e).mono fun _ hr j => h _ j i e k hr⟩
  | write γ f hf =>
    have : ∀ᶠ C : ℝ in atTop, ∀ i j, |(f i j : ℝ)| ≤ C :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
    obtain ⟨C,hc,h⟩ := ((eventually_ge_atTop 3).and this).exists
    exact ⟨C, by linarith, (course_window b hf.fixed).mono
      fun _ hw _ => .write hc ⟨hf.flag, h⟩ hw γ⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
