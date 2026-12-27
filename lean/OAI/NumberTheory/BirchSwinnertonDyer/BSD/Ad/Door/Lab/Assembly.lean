module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab.Provision

/-!
# Arithmetic assembly of a jump

* Provide the slides by splitting through the origin.
* Enamel factors come from single knobs, subject to a deck/flag relation.
* The register relabeling at a desk splits as a passive permutation times
  the active deck permutation.
* Choose a (clean) tray for arithmetic labels; on each ray, relabel
  by the passive permutation, giving a tray for geometric labels.
  The enamel relation is satisfied with the desired flags.

Thus we can provide the whole flight, proving `CanJump`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
open Cal Glide H.Row Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
    {b : Batch B t a} {T : Tile} {W : Lab b T}
    {j : ℕ} {P Q : Pier B t} {M N : ℕ → ℕ}
    {Z : Slot}

private def post (M) (p : W.Flags Z) : W.Flags (Cage Z M) :=
  fun r => (Reindex.refl _).mul (p r)

/-! ## Slides -/

private def signCoord (d : ℤ) (r : W.Ray) (P : Pier B t) (i) :=
  (d : ℂ) * RS.Line.z (r.sit P i)

private lemma signed (hp : W.Serves P) (hc : ∀ r : W.Ray, W.Clear (r.sit P))
    {d : ℤ} (hd : |(d:ℝ)| = 1)
    (hm : Fits T j M) (hn : Fits T j N) (p : W.Flags Z) :
    W.Provision j 8 (post M p) (post N p) (fun r => slide Z M N (signCoord d r P)) := by
  let ρ : Castline W.S Z := fun _ => 1
  apply provision ρ hp hm hn
  · intro r
    refine Light.slide Z ?_ hm hn
    filter_upwards [(hc r).coord] with i hi
    rw [signCoord,norm_mul,Complex.norm_intCast,hd,one_mul]
    linarith [W.far_pos]
  classical
  rintro i ⟨k,x⟩ ⟨l,y⟩
  have e (r) :
      slide Z M N (signCoord d r P) i (post M p r i (k,x)) (post N p r i (l,y)) =
        if x = y then shift M N (signCoord d r P) i k l else 0 := by
    rw [slide,Mat.kron_apply,Mat.one_apply,Matrix.one_apply]
    change _ * (if p r i x = p r i y then _ else _) = _
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split
    · rw [mul_one]; rfl
    rw [mul_zero]
  rcases eq_or_ne x y with rfl|ne
  · have hl := (Nat.le_of_lt l.isLt).trans (hn i)
    right
    refine ⟨kin_self _ _,_,W.S.none_mem_knobs,l.val - k.val,le_trans (Nat.sub_le ..) hl,
      l.val.choose k.val * d ^ (l.val-k.val), ?_, fun r => ?_⟩
    · simp [abs_mul,abs_pow,hd]
      exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hl)
    beta_reduce
    rw [e,_root_.ite_eq_left rfl,shift,lane,Matrix.of_apply,signCoord,mul_pow,← mul_assoc]
    push_cast; rfl
  · exact .inl fun r => (e r).trans (_root_.ite_eq_right ne)

private lemma slides (hp : W.Serves P) (hq : W.Serves Q)
    (hx : ∀ r : W.Ray, W.Clear (r.sit P))
    (hy : ∀ r : W.Ray, W.Clear (r.sit Q))
    (hm : Fits T j M) (hn : Fits T j N) (p : W.Flags Z) :
    W.Provision j 16 (post M p) (post N p)
      (fun r => slide Z M N (distance (r.sit P) (r.sit Q))) := by
  have e (r : W.Ray) : distance (r.sit P) (r.sit Q) =
      signCoord (-1) r P + signCoord 1 r Q := by
    funext
    simp [distance,spanY,signCoord,sub_eq_neg_add]
  simp_rw [e,slide_split]
  rw [show (16:ℝ) = 8+8 by norm_num]
  exact (signed hq hy (by norm_num) hm hn p).mm (signed hp hx (by norm_num) hn hn p)

/-! ## Enamel and trays -/

variable {ρ : Castline W.S Z}

private lemma pigments (hp : W.Serves P) (hc : ∀ r : W.Ray, W.Clear (r.sit P))
    (hm : Fits T j M) {p q : W.Flags Z}
    (F : Panel W.S Z) (D : W.Ray → Panel W.S Z)
    (hf : ∀ i, Tint (ρ i) (F i))
    (hd : ∀ r i, Tint (ρ i) (D r i))
    (he : ∀ r i x y, D r i (p r i x) (q r i y) = W.S.deck (r.toll P) (F i x y)) :
    W.Provision j 8 (post M p) (post M q)
      (fun r => enamel M (D r) (r.sit P)) := by
  apply provision ρ hp hm hm (fun r => (hc r).enamel hm (hd r))
  rintro i ⟨k,x⟩ ⟨l,y⟩
  change W.Piece j P i (Kin (ρ i) x y)
    (fun r => glaze (D r i) _ (r.sit P i) (k,p r i x) (l,q r i y))
  by_cases h : Kin (ρ i) x y
  · simp_rw [glaze_apply,he]
    split
    · exact .inr ⟨h,_,W.S.some_mem_knobs ((hf i).mem x y),
        k.val - l.val,(Nat.sub_le ..).trans ((Nat.le_of_lt k.isLt).trans (hm i)),
        1, by simpa using (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)),
        fun r => by rw [Int.cast_one,one_mul]; rfl⟩
    exact .inl fun _ => rfl
  refine .inl fun r => glaze_zero ?_
  rw [he,(hf i).zero x y h,map_zero]

open _root_.Matrix Matrix in
private lemma relabel {S : Stock B t} {Z : Type} [Fintype Z] [DecidableEq Z]
    {π : S.G →* Equiv.Perm Z} {P : S.Paint π} (h : P.Clean S.dyes)
    (e : Equiv.Perm Z) (he : ∀ g x, e (π g x) = π g (e x)) :
    ∃ Q : S.Paint π, Q.Clean S.dyes ∧
      (∀ x y, Q.F (e x) (e y) = P.F x y) ∧ (∀ x y, Q.H (e x) (e y) = P.H x y) := by
  have e' g x : e.symm (π g x) = π g (e.symm x) := by apply e.injective; simp [he]
  refine ⟨⟨P.F.submatrix e.symm e.symm, P.H.submatrix e.symm e.symm,
    ?_, by simp [P.left,e'], by simp [P.right,e']⟩, ?_, by simp, by simp⟩
  · rw [submatrix_mul_equiv,P.cancel]
    ext; simp [one_apply]
  · refine ⟨fun _ _ => h.F_mem ..,fun _ _ => h.H_mem ..,
      fun x y ne => h.supported (e.symm x) (e.symm y) ?_⟩
    rintro ⟨g,hg⟩
    exact ne ⟨g,e.symm.injective ((e' g x).trans hg)⟩

private lemma fullStep (h : W.Ready P Q) (hm : Fits T j M) (hn : Fits T j N)
    (e px py : W.Flags Z)
    (he : ∀ r i g x, e r i (ρ i g x) = ρ i g (e r i x))
    (hx : ∀ r i x, px r i x = e r i (ρ i (r.toll P) x))
    (hy : ∀ r i x, py r i x = e r i (ρ i (r.toll Q) x)) :
    ∃ u : W.Ray → Tray ρ, W.Provision j 48 (post N py) (post N px)
      (fun r => (u r).flight M N (r.sit P) (r.sit Q)) := by
  classical
  let v : Tray ρ := ⟨_,fun i => W.S.clean (ρ i)⟩
  choose D hD hf hk using fun r i => relabel (v.clean i) (e r i) (he r i)
  let u r : Tray ρ := ⟨D r,hD r⟩
  have l r := (h.trip r).left
  have s r := (h.trip r).right
  have F := pigments h.right s hm (p:=py) (q:=e) v.F (fun r => (u r).F)
    (ρ:=ρ) (fun i => tintF (v.clean i)) (fun r i => tintF ((u r).clean i))
    (fun r i x y => by rw [hy]; exact (hf ..).trans ((v.P i).left ..).symm)
  have H := pigments h.left l hn (p:=e) (q:=px) v.H (fun r => (u r).H)
    (ρ:=ρ) (fun i => tintH (v.clean i)) (fun r i => tintH ((u r).clean i))
    (fun r i x y => by rw [hx]; exact (hk ..).trans ((v.P i).right ..).symm)
  rw [show (48:ℝ) = 16+(8+(16+8)) by norm_num]
  exact ⟨u,(slides h.right h.left s l hn hm py).mm
    (F.mm ((slides h.left h.right l s hm hn e).mm H))⟩

/-! ## Assembly -/

private lemma jump {c : Bool} {x y : Desk b} (s : b.J)
    (hj : Jump c (x s) (y s)) (he : ∀ i, i ≠ s → x i = y i)
    (h : W.Ready (x s) (y s)) :
    W.Made j 48 c x y 0 := by
  choose p hp hx hy using fun r : W.Ray =>
    W.rig.passive s (r.toll ∘ x) (r.toll ∘ y) (fun i hi => congrArg r.toll (he i hi))
  let e : W.Flags (Pack b T) := fun r i => liftMain b T i (p r)
  let d (x : Desk b) : W.Flags (Pack b T) := fun r i => liftMain b T i (r.tag x)
  obtain ⟨u,G,hG,hs⟩ := fullStep (ρ:=W.active s) h (fits_target T j c) (fits_q T j)
    e (d x) (d y)
    (fun r i g a => Equiv.congr_fun ((hp r g).map (liftMain b T i)).eq a)
    (fun r i _ => by unfold d Ray.tag; rw [hx,map_mul]; rfl)
    (fun r i _ => by unfold d Ray.tag; rw [hy,map_mul]; rfl)
  exact ⟨G,hG,fun r => ⟨_,sound (u r) r (by norm_num) hj he h,hs r⟩⟩

theorem canJump : CanJump :=
  ⟨48,by norm_num,fun _ _ => jump⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
