module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Profiles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Elementary

/-!
# Sublinear depth rates, shape reparametrization and pole payments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

section Rate

variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]

/-- Monotone sublinear on the nonnegative cone (only that cone is used). -/
structure Rate (f : S → T) [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
    [IsOrderedAddMonoid T] [PosSMulMono ℝ T] : Prop where
  mono {s t : S} : 0 ≤ s → s ≤ t → f s ≤ f t
  add {s t : S} : 0 ≤ s → 0 ≤ t → f (s + t) ≤ f s + f t
  scale {r : ℝ} {s : S} : 0 ≤ r → 0 ≤ s → f (r • s) = r • f s

variable [IsOrderedAddMonoid T] [PosSMulMono ℝ T] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

namespace Rate

variable {f : S → T} (h : Rate f) {s t e : S} {δ : ℝ}

include h

theorem zero : f 0 = 0 := by
  simpa only [zero_smul] using h.scale (r := 0) le_rfl (s := 0) le_rfl

theorem nonneg (hs : 0 ≤ s) : 0 ≤ f s := h.zero.ge.trans (h.mono le_rfl hs)

theorem add_pos (s t : S) : f (s + t)⁺ ≤ f s⁺ + f t⁺ :=
  (h.mono (posPart_nonneg _) (pos_add_le ..)).trans
    (h.add (posPart_nonneg _) (posPart_nonneg _))

theorem mono_add (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hst : s ≤ t + δ • e) : f s ≤ f t + δ • f e := by
  rw [← h.scale hδ he]
  exact (h.mono hs hst).trans (h.add ht (smul_nonneg hδ he))

theorem sub (s : S) (he : 0 ≤ e) (hδ : 0 ≤ δ) :
    f s⁺ - δ • f e ≤ f (s - δ • e)⁺ :=
  sub_le_iff_le_add.mpr (h.mono_add (posPart_nonneg _) (posPart_nonneg _) he hδ
    (sub_le_iff_le_add.mp (pos_sub_le (smul_nonneg hδ he) s)))

theorem scale_pos (hδ : 0 ≤ δ) (s : S) :
    f (δ • s)⁺ = δ • f s⁺ := by
  rw [pos_smul hδ, h.scale hδ (posPart_nonneg _)]

theorem live {I : Band} (hs : Live I s) : Live I (f s⁺) :=
  hs.imp_right fun hs => by rw [posPart_of_nonpos hs, h.zero]

end Rate

theorem rate_smul {a : T} (ha : 0 ≤ a) : Rate (fun r : ℝ => r • a) where
  mono _ h := smul_le_smul_of_nonneg_right h ha
  add _ _ := (add_smul ..).le
  scale _ _ := mul_smul ..

theorem rate_id : Rate (fun s : S => s) where
  mono _ h := h
  add _ _ := le_rfl
  scale _ _ := rfl

theorem rate_zero : Rate (fun _ : S => (0:T)) where
  mono _ _ := le_rfl
  add _ _ := (zero_add _).ge
  scale _ _ := (smul_zero _).symm

theorem rate_fst : Rate (Prod.fst : S × T → S) where
  mono _ h := h.1
  add _ _ := le_rfl
  scale _ _ := rfl

theorem rate_snd : Rate (Prod.snd : S × T → T) where
  mono _ h := h.2
  add _ _ := le_rfl
  scale _ _ := rfl

namespace Rate

variable {f g : S → T}

theorem plus (h : Rate f) (k : Rate g) : Rate (fun s => f s + g s) where
  mono hs hst := add_le_add (h.mono hs hst) (k.mono hs hst)
  add hs ht := (add_le_add (h.add hs ht) (k.add hs ht)).trans (add_add_add_comm ..).le
  scale hr hs := by rw [h.scale hr hs, k.scale hr hs, smul_add]

theorem sup (h : Rate f) (k : Rate g) : Rate (fun s => f s ⊔ g s) where
  mono hs hst := sup_le_sup (h.mono hs hst) (k.mono hs hst)
  add hs ht := sup_le
    ((h.add hs ht).trans (add_le_add le_sup_left le_sup_left))
    ((k.add hs ht).trans (add_le_add le_sup_right le_sup_right))
  scale hr hs := by
    rw [h.scale hr hs, k.scale hr hs, sup_eq_add_posPart_sub, sup_eq_add_posPart_sub,
      smul_add, ← smul_sub, pos_smul hr]

variable {V : Type} [AddCommGroup V] [Lattice V] [Module ℝ V]
  [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

theorem pair {g : S → V} (h : Rate f) (k : Rate g) : Rate (fun s => (f s, g s)) where
  mono hs hst := ⟨h.mono hs hst, k.mono hs hst⟩
  add hs ht := ⟨h.add hs ht, k.add hs ht⟩
  scale hr hs := Prod.ext (h.scale hr hs) (k.scale hr hs)

theorem comp {g : V → S} (h : Rate f) (k : Rate g) : Rate (fun s => f (g s)) where
  mono hs hst := h.mono (k.nonneg hs) (k.mono hs hst)
  add hs ht := (h.mono (k.nonneg (add_nonneg hs ht)) (k.add hs ht)).trans
    (h.add (k.nonneg hs) (k.nonneg ht))
  scale hr hs := by rw [k.scale hr hs, h.scale hr (k.nonneg hs)]

end Rate

end Rate

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}
variable {X : Shape B S}

section

variable {T : Type} [AddCommGroup T] [Lattice T]

/-- Change depth coordinate. -/
def change (X : Shape B S) (f : T → S) : Shape B T where
  level I p t := X.level I p (f t⁺)

theorem change_level (f : T → S) (I : Band) (p : U) (t : T) :
    (X.change f).level I p t = X.level I p (f t⁺) := rfl

/-- Charge additional pole in exchange for depth. -/
def pay (X : Shape B T) (f : T → U) : Shape B T where
  level I p t := X.level I (p - f t⁺) t

theorem pay_level (Y : Shape B T) (f : T → U) (I : Band) (p : U) (t : T) :
    (Y.pay f).level I p t = Y.level I (p - f t⁺) t := rfl

/-- Wire with linear unary decrement. -/
def unary (B : Budget R U) [Module ℝ U] (a : U) : Shape B ℝ :=
  (flat B ℝ).pay (fun t => t • a)

end

variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

namespace Regular

variable {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
  [IsOrderedAddMonoid T] [PosSMulMono ℝ T] (h : X.Regular)
include h

theorem change {f : T → S} (hf : Rate f) : (X.change f).Regular where
  zero _ _ := by rw [change_level, posPart_zero, hf.zero, h.zero]
  pos _ _ _ := by simp [change_level]
  mono hi hp ht := h.mono hi hp (hf.mono (posPart_nonneg _) (posPart_mono ht))
  slice_mem _ hx := h.slice_mem _ hx
  closed hd he hx := h.closed hd (hf.nonneg he) (fun ε hε =>
    h.mono le_rfl le_rfl (hf.sub _ he hε.le) (hx ε hε))
  mul hi hj hx hy := h.mono le_rfl le_rfl (hf.add_pos ..)
    (h.mul (hf.live hi) (hf.live hj) hx hy)

theorem pay {f : S → U} (hf : Rate f) : (X.pay f).Regular where
  zero _ _ := by rw [pay_level, posPart_zero, hf.zero, sub_zero, h.zero]
  pos _ _ _ := by rw [pay_level, pay_level, h.pos, posPart_of_nonneg (posPart_nonneg _)]
  mono hi hp ht := h.mono hi (sub_le_sub hp (hf.mono (posPart_nonneg _) (posPart_mono ht))) ht
  slice_mem _ hx := h.slice_mem _ hx
  closed := by
    intro I p d t x e hd he hx
    refine h.closed (add_nonneg hd (hf.nonneg he)) he (fun ε hε =>
      h.mono le_rfl ?_ le_rfl (hx ε hε))
    rw [smul_add, ← add_assoc, ← add_sub_right_comm, sub_add]
    exact sub_le_sub le_rfl (hf.sub _ he hε.le)
  mul := by
    intro I J p q s t x y hi hj hx hy
    refine h.mono le_rfl ?_ le_rfl (h.mul hi hj hx hy)
    rw [sub_add_sub_comm]
    exact sub_le_sub le_rfl (hf.add_pos ..)

theorem of_short {I : Band} {C : ℝ → U} {v : ℝ → S}
    {d : U} {e : S} {x : R} (hx : x ∈ B.part I) (hd : 0 ≤ d) (he : 0 ≤ e)
    (H : ∀ ε : ℝ, 0 < ε → ∀ J ≤ I, J.span ≤ ε → ∀ p t,
        (∀ r ∈ J.range, C r ≤ p) → (∀ r ∈ J.range, t ≤ (v r)⁺) →
        B.slice J x ∈ X.level J (p + ε • d) (t - ε • e)) :
    x ∈ X.family I C v := by
  refine ⟨hx, fun J hJ p t hp ht => h.closed hd he (fun ε hε => ?_)⟩
  refine J.induction_small (fun K => B.slice K x ∈ X.level K _ _) hε ?_ ?_
  · intro K hK hk
    exact H ε hε K (hK.trans hJ) hk p t
      (fun r hr => hp r (Band.range_mono hK hr))
      (fun r hr => ht r (Band.range_mono hK hr))
  · intro _ _ _ _ hs hL hH
    rw [B.slice_split hs, h.split hs]
    exact AddSubgroup.add_mem_sup hL hH

theorem change_family {f : T → S} (hf : Rate f)
    {I : Band} (C : ℝ → U) {v : ℝ → T} (hv : I.Lip v) :
    (X.change f).family I C v = X.family I C (fun r => f (v r)⁺) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨e, he⟩ := lip_pos hv
    refine h.of_short hx.1 (d := 0) le_rfl (hf.nonneg he.nonneg) ?_
    intro ε hε J hJ hj p t hp ht
    rw [smul_zero, add_zero]
    -- Test the change at outer depth (value at left minus error).
    have htest := hx.2 J hJ _ _ hp (fun r hr =>
      sub_le_iff_le_add.mpr ((he.mono hJ).small hj J.lo_mem hr))
    have hlow : t ≤ f (v J.lo)⁺ := (ht _ J.lo_mem).trans
      (posPart_of_nonneg (hf.nonneg (posPart_nonneg _))).le
    have hscale := hf.sub ((v J.lo)⁺) he.nonneg hε.le
    rw [posPart_of_nonneg (posPart_nonneg _)] at hscale
    exact h.mono le_rfl le_rfl ((sub_le_sub hlow le_rfl).trans hscale) htest
  · intro x hx
    exact ⟨hx.1, fun J hJ p t hp ht =>
      hx.2 J hJ p (f t⁺) hp (fun r hr =>
        (hf.mono (posPart_nonneg _) (sup_le (ht r hr) (posPart_nonneg _))).trans
          (le_posPart _))⟩

theorem pay_family {f : S → U} (hf : Rate f)
    {I : Band} (C : ℝ → U) {v : ℝ → S} (hv : I.Lip v) :
    (X.pay f).family I C v = X.family I (fun r => C r - f (v r)⁺) v := by
  apply le_antisymm
  · intro x hx
    obtain ⟨e, he⟩ := lip_pos hv
    have he' := add_nonneg he.nonneg he.nonneg
    refine h.of_short hx.1 (hf.nonneg he') (e := 0) le_rfl ?_
    intro ε hε J hJ hj p t hp ht
    rw [smul_zero, sub_zero]
    let s := t ⊔ ((v J.lo)⁺ - ε • e)
    let q := p + ε • f (e+e)
    have hs r (hr : r ∈ J.range) : s ≤ (v r)⁺ :=
      sup_le (ht r hr) (sub_le_iff_le_add.mpr ((he.mono hJ).small hj J.lo_mem hr))
    have hq r (hr : r ∈ J.range) : C r ≤ q + f s⁺ := by
      dsimp only [q]
      rw [add_assoc, add_comm (ε • _)]
      refine (sub_le_iff_le_add.mp (hp r hr)).trans (add_le_add le_rfl ?_)
      refine hf.mono_add (posPart_nonneg _) (posPart_nonneg _) he' hε.le ?_
      rw [smul_add, ← add_assoc]
      exact ((he.mono hJ).small hj hr J.lo_mem).trans <|
        add_le_add (sub_le_iff_le_add.mp (le_sup_right.trans (le_posPart s))) le_rfl
    have htest := hx.2 J hJ _ _ hq hs
    rw [pay_level, add_sub_cancel_right] at htest
    exact h.mono le_rfl le_rfl le_sup_left htest
  · intro x hx
    exact ⟨hx.1, fun J hJ p t hp ht =>
      hx.2 J hJ (p - f t⁺) t (fun r hr => sub_le_sub (hp r hr)
        (hf.mono (posPart_nonneg _) (sup_le (ht r hr) (posPart_nonneg _)))) ht⟩

theorem family_congr {I : Band} {C D : ℝ → U} {v w : ℝ → S}
    (hp : ∀ r ∈ I.range, C r = D r) (ht : ∀ r ∈ I.range, v r = w r) :
    X.family I C v = X.family I D w :=
  le_antisymm
    (h.family_mono le_rfl (fun r hr => (hp r hr).le) (fun r hr => (ht r hr).ge))
    (h.family_mono le_rfl (fun r hr => (hp r hr).ge) (fun r hr => (ht r hr).le))

theorem change_cone {f : T → S} (hf : Rate f) (I : Band) (a : U) (t : T) :
    (X.change f).cone I a t = X.cone I a (f t⁺) :=
  (h.change_family hf _ (I.lip_smul t)).trans
    (h.family_congr (fun _ _ => rfl) fun _ hr => hf.scale_pos (I.lo_nonneg.trans hr.1) _)

theorem pay_cone {f : S → U} (hf : Rate f) (I : Band) (a : U) (s : S) :
    (X.pay f).cone I a s = X.cone I (a - f s⁺) s :=
  (h.pay_family hf _ (I.lip_smul s)).trans
    (h.family_congr (fun _ hr => by
      rw [smul_sub, hf.scale_pos (I.lo_nonneg.trans hr.1)]) fun _ _ => rfl)

end Regular

variable {a : U}

theorem unary_regular (h : B.Closed) (ha : 0 ≤ a) : (unary B a).Regular :=
  (flat_regular h).pay (rate_smul ha)

theorem unary_cone (h : B.Closed) (ha : 0 ≤ a) (I : Band) (p : U) (s : ℝ) :
    (unary B a).cone I p s = B.family I (fun r => r • (p - s⁺ • a)) :=
  ((flat_regular h).pay_cone (rate_smul ha) I p s).trans (flat_family ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
