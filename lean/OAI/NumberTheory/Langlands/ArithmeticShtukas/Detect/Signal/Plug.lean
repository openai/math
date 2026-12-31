module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Switching path rank comparisons

Critical point: target of the full arrow may be identified with the
other target only on a further display. Can't iterate the action
through that display. Instead continue after factoring the arrow,
at **lower** floor so the final factor stays mono (in rank) even after
iterating. It's vital to control not just applying a bow to an object,
but applying it to an arrow. That way at the next step we apply it to
the other factor, using intrinsic comparison isos on the source.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory Limits

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
  {a : Bow C} {b : Bow D} {F : C ⥤ D} {S : Set (C ⥤ D)}
  {X Y : C} {p k δ : ℝ}

namespace Show
variable (s : Show P Q F k)
include s

lemma mass (X : C) : Q.mass (F.obj X) = k * P.mass X :=
  (s.display.mass X).trans (P.scale_mass s.pos 0 X)

lemma z (X : C) : Q.Z (F.obj X) = k • P.Z X := by
  rw [s.display.charge, P.scale_Z s.pos]; simp

lemma high : Q.High p (F.obj X) ↔ P.High p X := by rw [s.display.high_iff, P.scale_high, sub_zero]

lemma low : Q.Low p (F.obj X) ↔ P.Low p X := by rw [s.display.low_iff, P.scale_low, sub_zero]

lemma ge : Q.Ge p (F.obj X) ↔ P.Ge p X := by rw [s.display.ge_iff, P.scale_ge, sub_zero]

lemma rk (p) (f : X ⟶ Y) : Q.rk p (F.map f) = k * P.rk p f := by
  obtain ⟨_,_,t⟩ := C.cone f
  rw [s.display.rk, Price.rk_cone _ _ t, P.rk_cone _ t]
  simp only [P.scale_D s.pos, sub_zero]
  ring

end Show

lemma Plug.switch (h : Plug P a Q b F k) : Switch P a Q b {F} k where
  shows := by rintro _ rfl; exact h.toShow
  half := by rintro _ rfl _ _ f; exact ⟨_, rfl, h.half f⟩

lemma Half.factor {A B I K L : C} {g : B ⟶ Y}
    {u : K ⟶ A} {r : A ⟶ I} {j : I ⟶ X} {v : X ⟶ L}
    (t : C.tri u r) (hk : P.High p K) (t' : C.tri j v) (hl : P.Low (p+1) L)
    (hx : P.Low (p+1) X)
    (h : Half P (r ≫ j) g) :
    ∃ (e : A ≅ B) (j' : I ⟶ Y) (M : C) (w : Y ⟶ M),
      r ≫ j' = e.hom ≫ g ∧ C.tri j' w ∧ P.Low (p+1) M := by
  obtain ⟨e,D,Q,G,s,i,hi⟩ := h
  have low := Q.low_iso (s.low hx) i
  have z : u ≫ e.hom ≫ g = 0 := by
    apply s.short_zero hk (s.low_iff.mp low)
    rw [G.map_comp, ← hi, G.map_comp, Category.assoc, (s.exact t).comp_assoc, zero_comp]
  obtain ⟨j',hj⟩ := t.desc z
  obtain ⟨_,_,a⟩ := C.cone j'
  refine ⟨e,_,_,_,hj,a,s.low_iff.mp ?_⟩
  have h : G.map j ≫ i.hom = G.map j' := by
    apply Q.desc_ext (s.exact t) (s.high hk) low
    rw [← Category.assoc, ← G.map_comp, hi, ← G.map_comp, hj]
  have t'' : D.tri (G.map j') (i.inv ≫ G.map v) :=
    (s.exact t').of_iso (.refl _) i (.refl _) (by simpa using h) (by simp)
  exact Q.low_iso (s.low hl) (t''.cone_iso (s.exact a)).choose

/-- Continue a path; factor off `j` which stays mono for path rank. -/
lemma forward {I L : C} {r : a.A.obj X ⟶ I} {j : I ⟶ a.T.obj Y} {v : a.T.obj Y ⟶ L}
    {f : X ⟶ Y} (h : r ≫ j = a.act f) (t : C.tri j v)
    (d : Bow C) (hl : P.Low (p+1) (d.T.obj L)) :
    P.rk p ((a*d).act f) = P.rk p (d.act r) := by
  unfold Bow.act
  rw [Bow.mul_beta]
  change P.rk p (d.A.map (a.A.map f) ≫ d.A.map (a.β.app Y) ≫ d.β.app _) = _
  rw [← Category.assoc, ← d.A.map_comp]
  unfold Bow.act at h
  rw [← h, d.A.map_comp, Category.assoc, d.β.naturality, ← Category.assoc]
  exact P.rk_comp_mono (P.rk_mono_of_low (d.exactT t) hl) _

lemma dst_sends (ha : P.Sends P a.T δ) (j : ℕ) : P.Sends P (a^j).T (j*δ) := by
  induction j with
  | zero => simp; exact (Price.Display.refl P).sends
  | succ j ih => rw [pow_succ]; push_cast; rw [add_mul,one_mul]; exact ih.trans ha

lemma act_iso {Z : C} (p : ℝ) (e : X ≅ Y) (r : Y ⟶ Z) :
    P.rk p (a.act (e.hom ≫ r)) = P.rk p (a.act r) := by
  unfold Bow.act
  rw [a.A.map_comp, Category.assoc, Price.rk_iso_comp]

lemma Switch.rk_act (s : Switch P a Q b S k) (hs : F ∈ S)
    (ha : P.Sends P a.T δ) (hb : Q.Sends Q b.T δ) (hd : 0 ≤ δ)
    {n : ℕ} (hn : n*δ ≤ 1/8)
    (hy : P.Low (p+7/8 - n*δ) Y) (f : X ⟶ Y) :
    Q.rk p ((b^n).act (F.map f)) = k * P.rk p ((a^n).act f) := by
  induction n generalizing X Y F with
  | zero =>
    rw [pow_zero, pow_zero]
    change Q.rk p (F.map f ≫ 𝟙 _) = k * P.rk p (f ≫ 𝟙 _)
    rw [Category.comp_id, Category.comp_id]
    exact (s.shows F hs).rk p f
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn hy
    rw [pow_succ', pow_succ']
    have nn : n*δ ≤ 1/8 := by linarith
    have lh : P.Low (p-1/8+1) (a.T.obj Y) :=
      P.low_mono (ha.low hy) (by linarith [show 0 ≤ n*δ from by positivity])
    obtain ⟨I,r,j,h,⟨_,_,tr,hk⟩,_,_,tj,hl⟩ := P.factor (p-1/8) (a.act f)
    have hi : P.Low (p+7/8 - n*δ) I :=
      P.low_left tj.ext (P.low_mono (ha.low hy) (by linarith)) hl (by linarith)
    rw [forward h tj (a^n) (P.low_mono ((dst_sends ha n).low hl) (by linarith))]
    obtain ⟨G,hG,hf⟩ := s.half F hs f
    have sh := s.shows G hG
    rw [← h, G.map_comp] at hf
    obtain ⟨e,j',_,_,h',t',l'⟩ := Half.factor (sh.display.exact tr) (sh.high.mpr hk)
      (sh.display.exact tj) (sh.low.mpr hl) (sh.low.mpr lh) hf
    have h'' : (e.symm.hom ≫ G.map r) ≫ j' = b.act (F.map f) := by
      rw [Category.assoc, h']
      exact e.inv_hom_id_assoc _
    rw [forward h'' t' (b^n) (Q.low_mono ((dst_sends hb n).low l') (by linarith)), act_iso]
    exact ih hG nn hi r

lemma Switch.rank (s : Switch P a Q b S k) (hs : F ∈ S)
    (ha : P.Sends P a.T δ) (hb : Q.Sends Q b.T δ) (hd : 0 ≤ δ)
    {n : ℕ} (hn : n*δ ≤ 1/8) (hx : P.Low (p+3/4) X) :
    ρ Q b n p (F.obj X) = k * ρ P a n p X := by
  have h := s.rk_act hs ha hb hd hn (p := p) (P.low_mono hx (by linarith)) (𝟙 X)
  simpa [Bow.act, ρ] using h

lemma Plug.rank (s : Plug P a Q b F k)
    (ha : P.Sends P a.T δ) (hb : Q.Sends Q b.T δ) (hd : 0 ≤ δ)
    {n : ℕ} (hn : n*δ ≤ 1/8) (hx : P.Low (p+3/4) X) :
    ρ Q b n p (F.obj X) = k * ρ P a n p X :=
  s.switch.rank rfl ha hb hd hn hx

lemma ρ_iso (P : Price C) (a : Bow C) (n : ℕ) (p : ℝ) (i : X ≅ Y) :
    ρ P a n p X = ρ P a n p Y := by
  unfold ρ
  rw [← P.rk_comp_iso p _ ((a^n).T.map i.hom), ← (a^n).β.naturality, Price.rk_iso_comp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
