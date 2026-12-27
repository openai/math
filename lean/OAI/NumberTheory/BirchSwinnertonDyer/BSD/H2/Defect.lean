module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameShear

/-!
# Emitting almost additive maps

`Carries x u y` means emission along the additive-label morphism `u`.
Lemmas follow H on small additive defect. In particular, a shear by an
almost additive map transports emitters, caps and target emission tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open BSD.P2.Count

namespace BSD.H2
open Label (Map)

variable {σ : Scale} {A B C D : Label σ}

private theorem factor_small (f : Map A B) (hf : cost σ f = 0) :
    ∃ M : Label σ, M.rate = 0 ∧
      ∃ r : Map A M, ∃ p : Map M B, f = fun n => p n ∘ r n := by
  let V (n) := Set.range (f n)
  let k (n) := (V n).ncard
  have nz (n) : NeZero (k n) :=
    ⟨((Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)).ne'⟩
  let M (n) := Letter.of (ZMod (k n))
  have card (n) : Nat.card (M n) = k n :=
    (Nat.card_congr (Letter.equiv (ZMod (k n))).symm.toEquiv).trans (Nat.card_zmod _)
  have rate : rate σ (fun n => Nat.card (M n)) = 0 := by
    simp only [card]; exact hf
  let e (n) : V n ≃ M n :=
    (Finite.equivFin (V n)).trans ((finCongr
      ((Nat.card_coe_set_eq (V n)).trans (card n).symm)).trans (Finite.equivFin (M n)).symm)
  refine ⟨⟨M,rate.trans_ne ENNReal.zero_ne_top⟩,
    (congrArg ENNReal.toReal rate).trans ENNReal.toReal_zero,
    fun n a => e n ⟨f n a, ⟨a,rfl⟩⟩, fun n m => ((e n).symm m).val, ?_⟩
  funext n a
  exact (congrArg Subtype.val ((e n).symm_apply_apply ⟨f n a, ⟨a,rfl⟩⟩)).symm

variable {T : Therm σ} {x : T.pt A} {y : T.pt B} {z : T.pt C}
variable {f g : Label.Map A B}

theorem Therm.Lower.small_anchor (hx : T.Lower x) (t : ℝ) (hf : cost σ f = 0) :
    Emit x f (T.c t B) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨M,hm,r,p,rfl⟩ := factor_small f hf
  have h := ha.emit r
  rw [T.c_eq hm a t] at h
  exact (T.ea t).emit h p

theorem Therm.Lower.small (hx : T.Lower x) (hy : T.Upper y) (hf : cost σ f = 0) :
    Emit x f y :=
  let ⟨b,hb⟩ := hy
  (hx.small_anchor b hf).trans hb

theorem Emit.congr_small (h : Emit x f y) (hx : T.Lower x) (hy : T.Upper y)
    (hf : cost σ (f-g) = 0) : Emit x g y := by
  simpa using h.sub (hx.small hy hf)

private def defect (f : Map A B) (n : ℕ) (a b : A n) :=
  f n (a+b) - (f n a + f n b)

private theorem defect_small (hf : AlmostAdd σ f) (a b : Map C A) :
    cost σ (fun n p => defect f n (a n p) (b n p)) = 0 :=
  le_antisymm ((cost_reindex_le σ
    (fun n (z : A n × A n) => defect f n z.1 z.2)
    (fun n p => (a n p, b n p))).trans hf.le) zero_le

theorem Emit.comp_approx {g : Map B C}
    (h : Emit x f y) (k : Emit y g z) (hg : AlmostAdd σ g)
    (hx : T.Lower x) (hy : T.Lower y) (hz : T.Upper z) :
    Emit x (fun n => g n ∘ f n) z := by
  apply (fst_iff x y _ z).mp
  let d : Map (A ⊗ B) C := fun n p => defect g n p.2 (f n p.1)
  have hd : Emit (x ⊗ₛ y) d z := (hx.tensor hy).small hz <|
    defect_small hg (C := A ⊗ B) (fun _ => Prod.snd) (fun n p => f n p.1)
  exact ((h.difference k).sub hd).congr fun n p => by
    change _ - (_ - (g n p.2 + g n (f n p.1))) = _
    simp

/-- Quasiadditive shear acting on a capped target preserves arbitrary
emission tests into it. In the conjugation identity the defect is corrected
by a twist, fixing the product state by the fresh-register commutator.
We don't impose an upper cap on the source. -/
theorem Emit.act_shear_iff (hf : AlmostAdd σ f)
    (hz : T.Lower z) (g : Map C (A ⊗ B)) {w : T.pt (A ⊗ B)} (hw : T.Capped w) :
    Emit z (fun n => (Label.S f).hom n ∘ g n) (Label.S f ◃ w) ↔ Emit z g w := by
  let Sf := Label.S f
  let e := C ◁ᵢ Sf
  let Sg := Label.S g
  let S' := Label.S (fun n => Sf.hom n ∘ g n)
  let j := e ≪≫ S' ≪≫ e.symm ≪≫ Sg.symm
  let i : Map B (C ⊗ A ⊗ B) := fun _ b => (0,0,b)
  let d : Map (C ⊗ A ⊗ B) B :=
    fun n p => -defect f n p.2.1 (g n p.1).1
  have hd : cost σ d = 0 :=
    (cost_neg ..).trans
      (defect_small hf (C := C ⊗ A ⊗ B) (fun _ p => p.2.1) (fun n p => (g n p.1).1))
  have hj : j ◃ (z ⊗ₛ w) = z ⊗ₛ w := by
    obtain ⟨b,hb⟩ := hw.upper
    have hi : Emit (T.c b B) i (z ⊗ₛ w) :=
      (hb.emit (fun _ b => (0,b))).inr z
    apply ((hz.tensor hw.lower).small_anchor b hd).twist hi

    · intro n a b
      exact Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm rfl)
    · intro n a b
      change -defect _ _ (_ + 0) (g n (_ + 0)).1 = _
      simp [d]
    · intro n p
      let a := p.2.1
      let b₀ := p.2.2
      let a' := (g n p.1).1
      let b' := (g n p.1).2
      change (p.1, a + a' + -a',
        b₀ + f n a + (b' + f n a') + -f n (a+a') + -b') =
        (p.1 + 0, a + 0, b₀ + -defect f n a a')
      rw [add_zero,add_zero,add_neg_cancel_right]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      unfold defect
      change b₀ + f n a + (b' + f n a') + -f n (a+a') + -b' =
        b₀ + -(f n (a+a') - (f n a + f n a'))
      abel
  change S' ◃ (z ⊗ₛ Sf ◃ w) = z ⊗ₛ Sf ◃ w ↔ Sg ◃ (z ⊗ₛ w) = z ⊗ₛ w
  have comp : e ≪≫ S' = j ≪≫ Sg ≪≫ e := by
    ext
    simp [j]
  rw [← Device.act_whiskerLeft, ← Device.act_trans, comp,
      Device.act_trans, hj, Device.act_trans, Device.act_inj]

namespace Therm

variable {v : T.pt (A ⊗ B)}

/-- A shear with negligible range acts trivially on every capped state. -/
theorem Capped.shear_small (h : T.Capped v) (hf : cost σ f = 0) :
    Label.S f ◃ v = v := by
  let i : Map B (A ⊗ B) := fun _ b => (0,b)
  have small : cost σ (fun n (p : (A ⊗ B) n) => f n p.1) = 0 :=
    le_antisymm ((cost_reindex_le σ f (fun _ (p : _ × _) => p.1)).trans hf.le) zero_le
  obtain ⟨t,ht⟩ := h.upper
  apply (h.lower.small_anchor t small).twist (ht.emit i)
  · intro n a b; exact Prod.ext (zero_add _).symm rfl
  · intro n a b; change f n (_ + 0) = _; rw [add_zero]
  · intro n p; exact Prod.ext (add_zero p.1).symm rfl

end Therm

/-- Emission along an additive-label morphism (using some representative).
In the presence of lower and upper caps, independent of representative. -/
def Carries {X : Device (Label σ)} (x : X.pt A) (u : A.lab ⟶ B.lab) (y : X.pt B) : Prop :=
  ∃ f : Map A B, Lab.Rep u f ∧ Emit x f y

variable {u v : A.lab ⟶ B.lab}

theorem Emit.carries {X : Device (Label σ)} {x : X.pt A} {y : X.pt B} (h : Emit x f y) (hf : Lab.Rep u f) : Carries x u y :=
  ⟨_,hf,h⟩

namespace Carries

theorem emit (h : Carries x u y) (hx : T.Lower x) (hy : T.Upper y)
    (hf : Lab.Rep u f) : Emit x f y :=
  let ⟨_,hg,e⟩ := h
  e.congr_small hx hy ((hg.eq_iff hf).mp rfl)

theorem iff_emit (hx : T.Lower x) (hy : T.Upper y) (hf : Lab.Rep u f) :
    Carries x u y ↔ Emit x f y :=
  ⟨fun h => h.emit hx hy hf, fun h => h.carries hf⟩

theorem id_iff {y : T.pt A} (hx : T.Lower x) (hy : T.Upper y) :
    Carries x (𝟙 A.lab) y ↔ Emits x y :=
  iff_emit hx hy .id

theorem comp {v : B.lab ⟶ C.lab} (h : Carries x u y) (k : Carries y v z)
    (hx : T.Lower x) (hy : T.Lower y) (hz : T.Upper z) :
    Carries x (u ≫ v) z :=
  let ⟨_,hf,e⟩ := h
  let ⟨_,hg,d⟩ := k
  (e.comp_approx d hg.almostAdd hx hy hz).carries (hf.comp hg)

section
variable {X : Device (Label σ)} {x : X.pt A} {y : X.pt B}

theorem zero (x : X.pt A) (y : X.pt B) : Carries x 0 y :=
  (Emit.zero x y).carries .zero

theorem id {y : X.pt A} (h : Emits x y) : Carries x (𝟙 A.lab) y :=
  h.carries .id

theorem add (h : Carries x u y) (k : Carries x v y) : Carries x (u+v) y :=
  let ⟨_,hf,e⟩ := h
  let ⟨_,hg,d⟩ := k
  (e.add d).carries (hf.add hg)

theorem neg (h : Carries x u y) : Carries x (-u) y :=
  let ⟨_,hf,e⟩ := h
  e.neg.carries hf.neg

theorem sub (h : Carries x u y) (k : Carries x v y) : Carries x (u-v) y := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem fst (h : Carries x u y) (z : X.pt C) :
    Carries (x ⊗ₛ z) ((Lab.frame A.lab C.lab).fst ≫ u) y :=
  let ⟨_,hf,e⟩ := h
  (e.fst z).carries (Lab.Rep.fst.comp hf)

theorem snd (h : Carries x u y) (z : X.pt C) :
    Carries (z ⊗ₛ x) ((Lab.frame C.lab A.lab).snd ≫ u) y :=
  let ⟨_,hf,e⟩ := h
  (e.snd z).carries (Lab.Rep.snd.comp hf)

theorem inl (h : Carries x u y) (z : X.pt C) :
    Carries x (u ≫ (Lab.frame B.lab C.lab).inl) (y ⊗ₛ z) :=
  let ⟨_,hf,e⟩ := h
  (e.inl z).carries (hf.comp Lab.Rep.inl)

theorem inr (h : Carries x u y) (z : X.pt C) :
    Carries x (u ≫ (Lab.frame C.lab B.lab).inr) (z ⊗ₛ y) :=
  let ⟨_,hf,e⟩ := h
  (e.inr z).carries (hf.comp Lab.Rep.inr)

end
end Carries

namespace Therm

/-- Good gate: transports emission tests on capped targets.
Includes additive permutation and almost-additive shears. -/
def Gate (T : Therm σ) (e : A ≅ B) : Prop :=
  ∀ ⦃C⦄ ⦃z : T.pt C⦄, T.Lower z → ∀ ⦃x : T.pt A⦄, T.Capped x → ∀ g : Map C A,
    (Emit z (fun n => e.hom n ∘ g n) (e ◃ x) ↔ Emit z g x)

theorem Gate.of_add (e : A ≅ B)
    (he : ∀ n a b, e.hom n (a+b) = e.hom n a + e.hom n b) : T.Gate e :=
  fun _ _ _ _ _ g => Emit.act_tgt_iff e he _ g _

theorem Gate.braid : T.Gate (β_ A B) := .of_add _ (fun _ _ _ => rfl)

theorem Gate.shear (hf : AlmostAdd σ f) : T.Gate (Label.S f) :=
  fun _ _ hz _ hw g => Emit.act_shear_iff hf hz g hw

variable {e : A ≅ B}

theorem Gate.emits_iff (h : T.Gate e) {y : T.pt A} (hx : T.Lower x) (hy : T.Capped y) :
    Emits (e ◃ x) (e ◃ y) ↔ Emits x y :=
  (Emit.act_src_iff ..).trans (h hx hy A.identity)

theorem Gate.high_iff (h : T.Gate e) (hx : T.Capped x) (b : ℝ) :
    T.High b (e ◃ x) ↔ T.High b x := by
  have h := h.emits_iff (T.emitter_c b _).lower hx
  rwa [act_c] at h

theorem Bounds.act {a b : ℝ} (hx : T.Bounds a b x) (h : T.Gate e) :
    T.Bounds a b (e ◃ x) :=
  ⟨hx.low.act _, (h.high_iff hx.capped b).mpr hx.high⟩

theorem Capped.act (hx : T.Capped x) (h : T.Gate e) :
    T.Capped (e ◃ x) :=
  let ⟨_,_,hb⟩ := hx.exists_bounds
  (hb.act h).capped

theorem Emitter.act (hx : T.Emitter x) (h : T.Gate e) :
    T.Emitter (e ◃ x) :=
  ⟨hx.capped.act h, (h.emits_iff hx.lower hx.capped).mpr hx.self_emit⟩

theorem Gate.trans {d : B ≅ C} (h : T.Gate e) (k : T.Gate d) :
    T.Gate (e ≪≫ d) := by
  intro D z hz x hx g
  rw [Device.act_trans]
  exact (k hz (hx.act h) _).trans (h hz hx g)

theorem Emitter.carried {v : A.lab ≅ B.lab} (hx : T.Emitter x)
    (h : T.Gate e) (hf : Lab.Rep v.hom e.hom) (hb : Lab.Rep v.inv e.inv) :
    Carries x v.hom (e ◃ x) ∧ Carries (e ◃ x) v.inv x := by
  refine ⟨Emit.carries ((h hx.lower hx.capped A.identity).mpr hx.self_emit) hf,
    Emit.carries ?_ hb⟩
  rw [Emit.act_src_iff]
  exact hx.self_emit.congr fun n a =>
    (congrArg (fun p : A ⟶ A => p n a) e.hom_inv_id).symm

end Therm

/-- Shear on the first factor, i.e. `(b,a) → (b+f(a), a)`. -/
def Label.Sleft (f : Map A B) : B ⊗ A ≅ B ⊗ A :=
  β_ B A ≪≫ Label.S f ≪≫ β_ A B

theorem Therm.Gate.shearLeft (hf : AlmostAdd σ f) : T.Gate (Label.Sleft f) :=
  Gate.braid.trans ((Gate.shear hf).trans Gate.braid)

theorem Lab.Rep.shearLeft (hf : Lab.Rep u f) :
    Lab.Rep ((Lab.frame B.lab A.lab).swap.shearIso u).hom (Label.Sleft f).hom :=
  (Lab.Rep.id.add (Lab.Rep.snd.comp (hf.comp Lab.Rep.inl))).of_eq
    fun _ p => Prod.ext rfl (add_zero p.2)

theorem Lab.Rep.shearLeft_inv (hf : Lab.Rep u f) :
    Lab.Rep ((Lab.frame B.lab A.lab).swap.shearIso u).inv (Label.Sleft f).inv := by
  have q := hf.neg.shearLeft
  rw [SumFrame.shearIso_neg] at q
  exact q

theorem Lab.Rep.shear_inv (hf : Lab.Rep u f) :
    Lab.Rep ((Lab.frame A.lab B.lab).shearIso u).inv (Label.S f).inv := by
  rw [← Iso.symm_hom, ← SumFrame.shearIso_neg]
  exact hf.neg.shear

theorem Therm.Emitter.carried_shearLeft {w : T.pt (B ⊗ A)}
    (h : T.Emitter w) (hf : Lab.Rep u f) :
    Carries w ((Lab.frame B.lab A.lab).swap.shearIso u).hom (Label.Sleft f ◃ w) ∧
    Carries (Label.Sleft f ◃ w) ((Lab.frame B.lab A.lab).swap.shearIso u).inv w :=
  h.carried (.shearLeft hf.almostAdd) hf.shearLeft hf.shearLeft_inv

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
