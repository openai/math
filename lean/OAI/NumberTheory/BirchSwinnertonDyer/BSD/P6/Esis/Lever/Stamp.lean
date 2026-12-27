module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Split

/-!
# Uniform diagonal-coordinate profiles on the powers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

variable {D L ℓ i t : ℕ} [Tall D] [Tall L]

abbrev High (z : ℂ) : Prop := 0 < z.im

abbrev Crowd (L D) := Tile D → Finset (Tile L)

structure Stamp (d : D ∣ L) (ℓ i : ℕ) (C : Crowd L D) where
  hom (t : ℕ) : vine L t ⟶ vine D t
  a : ℕ
  b : ℕ
  r : ℕ
  s : ℕ
  ar : ℓ = a * r
  bs : ℓ = b * s
  ba : b * a = ℓ^i
  good : Label L → Prop
  adapt (M) : ∃ γ, good (tag γ M)
  color : Label L → Label D
  det (M) : (redLabel d M).val.det = ℓ^i * (color M).val.det
  map {t M} : good M → ∀ {z}, High z → ∀ x,
    (hom t).hom.app here (ch here M z x) =
      ch here (color M) (a/(b:ℂ)*z) (pinch b a ∘ x)
  split {M} : good M → ∀ (P : Tile D) (y : Tor),
    (∃ Q ∈ C P, spot M Q = y) ↔ pinch r s y = spot (color M) P

namespace Stamp

variable {d : D ∣ L} {C : Crowd L D} (s : Stamp d ℓ i C)

abbrev V (L t : ℕ) [Tall L] := (vine L t).pt here

abbrev run (t) : V L t → V D t := (s.hom t).hom.app here

lemma surj (y : V L t) :
    ∃ M, s.good M ∧ ∃ q : Plane t, High q.1 ∧ (book L t here).ch M q = y := by
  obtain ⟨M,q,h,rfl⟩ := (book L t here).onto y
  obtain ⟨γ,g⟩ := s.adapt M
  exact ⟨_,g,_,move_pos _ h,Book.switch _ γ M q h⟩

lemma onto (y : V L 0) :
    ∃ M, s.good M ∧ ∃ z, High z ∧ rootPt here M z = y := by
  obtain ⟨M,g,q,h,rfl⟩ := s.surj y
  exact ⟨_,g,_,h,(book_root ..).symm⟩

lemma root {M z} (g : s.good M) (hz : High z) :
    s.run 0 (rootPt here M z) =
      rootPt here (s.color M) (s.a / (s.b : ℂ)*z) := by
  rw [rootPt,run,s.map g hz,ch_root]

lemma chart {M} (g : s.good M) (q : Plane t) (h : High q.1) :
    s.run t ((book L t here).ch M q) = (book D t here).ch (s.color M)
      (s.a/(s.b:ℂ)*q.1, s.b • q.2.1, s.a • q.2.2) := by
  rw [book_ch,run,s.map g h,pinch_pos,book_ch]

lemma tune (x : V L t) : Nonempty (Tuning d ℓ i (s.hom t) C x) := by
  obtain ⟨M,g,p⟩ := s.surj x
  exact ⟨⟨_,_,_,_,s.ar,s.bs,M,_,s.det M,p,s.chart g,s.split g⟩⟩

variable [NeZero ℓ]

lemma pos : 0 < s.a ∧ 0 < s.b :=
  by
    have h : s.b * s.a ≠ 0 := s.ba.symm ▸ pow_ne_zero i (NeZero.ne _)
    exact ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul h),Nat.pos_of_ne_zero (left_ne_zero_of_mul h)⟩

lemma height {z} (hz : High z) : High (s.a/(s.b:ℂ)*z) := by
  unfold High
  rw [Complex.mul_im,Complex.div_natCast_im,Complex.div_natCast_re,
    Complex.natCast_im,Complex.natCast_re,zero_div,zero_mul,add_zero]
  exact mul_pos (div_pos (by exact_mod_cast s.pos.1) (by exact_mod_cast s.pos.2)) hz

lemma locally (x : V L t) :
    ∃ g, ((vine L t).scene here).toStage.LocalIso
      ((vine D t).scene here).toStage (s.run t) g x := by
  have a : 0 < (s.a:ℝ) := by exact_mod_cast s.pos.1
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.pos.2
  let e : Plane t ≃ₗ[ℝ] Plane t := LinearEquiv.prodCongr
    (.smulOfNeZero _ _ _ (div_pos a b).ne')
    (.prodCongr (.smulOfNeZero _ _ _ b.ne') (.smulOfNeZero _ _ _ a.ne'))
  have he (z : Plane t) : e z =
      (s.a/(s.b:ℂ)*z.1, s.b • z.2.1, s.a • z.2.2) := by
    change ((s.a/(s.b:ℝ)) • z.1,(s.b:ℝ) • z.2.1,(s.a:ℝ) • z.2.2) = _
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]; simp [Complex.real_smul]
  -- As for local_down
  obtain ⟨M,g,q,h,rfl⟩ := s.surj x
  obtain ⟨v,hv⟩ := (book L t here).local_ch M q h
  obtain ⟨_,hw⟩ := (book D t here).local_ch (s.color M) (e q)
    (by rw [he]; exact s.height h)
  have eq := (Stage.LocalIso.linear e q).trans hw
  have p : v ((book L t here).ch M q) = q := hv.left.eq_of_nhds
  rw [← p] at eq
  refine ⟨_,(hv.symm.trans eq).congr ?_ (.refl ..)⟩
  filter_upwards [hv.right,hv.symm.continuousAt.eventually
    (near_high (by rwa [p]))] with y ey hy
  simp only [he]
  rw [← s.chart g _ hy]
  exact congrArg _ ey

abbrev base : V L t → V L 0 := (foot L t).hom.app here

lemma comm (x : V L t) : s.run 0 (base x) = base (s.run t x) := by
  obtain ⟨M,g,q,h,rfl⟩ := s.surj x
  rw [book_ch,base,foot_ch _ _ h,s.root g h,run,s.map g h,
    base,foot_ch _ _ (s.height h)]

lemma fiber_degree (x : V D t) (y : V L 0) (e : s.run 0 y = base x) :
    Nat.card {w // s.run t w = x ∧ base w = y} = (ℓ^i)^t := by
  have : NeZero s.a := ⟨s.pos.1.ne'⟩
  have : NeZero s.b := ⟨s.pos.2.ne'⟩
  obtain ⟨M,g,z,hz,rfl⟩ := s.onto y
  rw [s.root g hz] at e
  obtain ⟨u,rfl⟩ := (fiber_ch _ _ (s.height hz) _).mp e.symm
  rw [← s.ba, ← degree u]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun w ↦ ⟨ch here M z w.val,
      by rw [run,s.map g hz,w.prop], foot_ch _ _ hz _⟩) ?_)
  constructor
  · exact fun _ _ e ↦ Subtype.ext (inj_ch _ _ hz (congrArg Subtype.val e))
  · rintro ⟨x,hx,b⟩
    obtain ⟨v,rfl⟩ := (fiber_ch _ _ hz _).mp b
    rw [run,s.map g hz] at hx
    exact ⟨⟨v, inj_ch _ _ (s.height hz) hx⟩, rfl⟩

end Stamp

/-! ### Aggregate traces -/

section

variable {A : Type*} [AddCommMonoid A] {X Y : Type*} {n : ℕ} {z : A}

structure Load (f : X → A) (n : ℕ) (z : A) : Prop where
  card : Nat.card X = n
  pos : 0 < n
  payload : ∑ᶠ x, f x = z

lemma load_swap {f : X → A} {g : Y → A} (e : X ≃ Y) (eq : ∀ x, g (e x) = f x)
    (h : Load f n z) : Load g n z := by
  refine ⟨(Nat.card_congr e.symm).trans h.card,h.pos,?_⟩
  rw [← h.payload, ← finsum_comp_equiv e]
  simp_rw [eq]

lemma Load.repeatOver {f : X → A} (h : Load f n z) {m : ℕ} (hm : 0 < m)
    (W : X → Type*) (card : ∀ x, Nat.card (W x) = m) :
    Load (fun y : Sigma W ↦ f y.1) (m*n) (m • z) := by
  let : Finite X := (Nat.card_pos_iff.mp (h.card.symm ▸ h.pos)).2
  let : ∀ x, Finite (W x) := fun x ↦ (Nat.card_pos_iff.mp ((card x).symm ▸ hm)).2
  let := Fintype.ofFinite X
  let : ∀ x, Fintype (W x) := fun _ ↦ Fintype.ofFinite _
  refine ⟨?_,mul_pos hm h.pos,?_⟩
  · rw [Nat.card_sigma]
    simp [card, ← Nat.card_eq_fintype_card,h.card,mul_comm]
  · rw [← h.payload,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
      Fintype.sum_sigma]
    simp [← Nat.card_eq_fintype_card,card,Finset.smul_sum]

end

open Stamp

variable {d : D ∣ L} {E : EC ℚ}
variable {J : Type} {C : J → Crowd L D}

abbrev Lakes (s : ∀ j, Stamp d ℓ i (C j)) (x : V D t) :=
  Σ j, {y // (s j).run t y = x}

abbrev atRoot (φ : PoseD D E) (y : V D 0) : E.pt here := φ.f.hom.app here y

def Rolls (s : ∀ j, Stamp d ℓ i (C j))
    (φ : PoseD D E) (ψ : PoseD L E) (a : ℤ) : Prop :=
  ∃ n, ∀ x : V D 0, Load (fun y : Lakes s x ↦ atRoot ψ y.2.val) n (a • atRoot φ x)

lemma Rolls.all [NeZero ℓ] {s : ∀ j, Stamp d ℓ i (C j)}
    {φ : PoseD D E} {ψ : PoseD L E} {a : ℤ} (h : Rolls s φ ψ a) (t) :
    ∃ n, ∀ x : V D t, Load (fun y : Lakes s x ↦ atRoot ψ (base y.2.val))
      n ((((ℓ:ℤ)^i)^t*a) • atRoot φ (base x)) := by
  obtain ⟨n,hn⟩ := h
  have hm : 0 < (ℓ^i)^t := pow_pos (pow_pos (NeZero.pos ℓ) _) _
  refine ⟨(ℓ^i)^t*n,fun x ↦ ?_⟩
  let W (y : Lakes s (base x)) := {w // (s y.1).run t w = x ∧ base w = y.2.val}
  let e : Sigma W ≃ Lakes s x :=
    { toFun := fun r ↦ ⟨r.1.1, r.2.val, r.2.prop.1⟩
      invFun := fun y ↦ ⟨⟨y.1, base y.2.val, by rw [Stamp.comm, y.2.prop]⟩,
        y.2.val, y.2.prop, rfl⟩
      left_inv := by
        rintro ⟨⟨_,y,_⟩,_,_,h⟩
        change base _ = y at h; subst y; rfl
      right_inv := fun _ ↦ rfl }
  rw [mul_smul, ← Nat.cast_pow, ← Nat.cast_pow, natCast_zsmul]
  refine load_swap e (fun r ↦ congrArg (atRoot ψ) r.2.prop.2)
    ((hn _).repeatOver hm W (fun y ↦ Stamp.fiber_degree _ x _ y.2.prop))

abbrev Gains (d : D ∣ L) (M : Label D) := {N // redLabel d N = M}

omit [Tall D] in
lemma gains_card (d : D ∣ L) (M : Label D) : Nat.card (Gains d M) = sheet d := by
  obtain ⟨N,rfl⟩ := redLabel_surjective d M
  exact Nat.card_congr ((redLabel d).fiberEquivKer N)

lemma atRoot_eq {φ : PoseD D E} {ψ : PoseD L E} (h : down d 0 ≫ φ.f = ψ.f)
    (M : Label L) {z : ℂ} (hz : High z) :
    atRoot ψ (rootPt here M z) = image φ (redLabel d M) z := by
  rw [atRoot, ← h]
  change φ.f.hom.app here ((down d 0).hom.app here _) = _
  rw [down_rootPt _ _ _ hz]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
