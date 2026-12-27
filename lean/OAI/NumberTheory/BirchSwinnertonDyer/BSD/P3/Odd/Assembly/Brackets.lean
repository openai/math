module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Retract
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Envelope

/-!
# Bracketing a trip

Extract unary operators from tensor arrows by sandwiching with retract
entries. The *round* identity transfers the composite as-is, summed
over retract entries and colors. These are identities of scalar arrows;
amplify as needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 Log BSD.Bound
open Trip

section

variable (R : Realization) (q : Couple)
variable {X X' D : RawOver (q.left R)} {Y Y' H : RawOver (q.right R)}

abbrev leftF := (q.L R).functor
abbrev rightF := (q.R' R).functor

local notation "Km" => Kronecker.map (q.K R)
local notation "Ko" => Kronecker.obj (q.K R)
local notation "Lm" => CategoryTheory.Functor.map (leftF R q)
local notation "Lo" => CategoryTheory.Functor.obj (leftF R q)
local notation "Rm" => CategoryTheory.Functor.map (rightF R q)
local notation "Ro" => CategoryTheory.Functor.obj (rightF R q)
local notation "Ul" => q.L₁ R
local notation "Ur" => q.R₁ R

@[reassoc]
private lemma map_map {U : RawOver (q.left R)} {V : RawOver (q.right R)}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : X' ⟶ U) (d : Y' ⟶ V) :
    Km a b ≫ Km c d = Km (a ≫ c) (b ≫ d) :=
  ((q.K R).map_comp ..).symm

@[reassoc]
private lemma rx_nat (a : X ⟶ X') :
    (q.rx R X).hom ≫ Lm a = Km a (𝟙 _) ≫ (q.rx R X').hom :=
  ((q.K R).runit_natural (q.L R) a).symm

@[reassoc]
private lemma lx_nat (b : Y ⟶ Y') :
    (q.lx R Y).hom ≫ Rm b = Km (𝟙 _) b ≫ (q.lx R Y').hom :=
  ((q.K R).lunit_natural (q.R' R) b).symm

@[reassoc]
private lemma rx_inv (a : X ⟶ X') :
    Lm a ≫ (q.rx R X').inv = (q.rx R X).inv ≫ Km a (𝟙 _) := by
  rw [← cancel_epi (q.rx R X).hom, rx_nat_assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

@[reassoc]
private lemma lx_inv (b : Y ⟶ Y') :
    Rm b ≫ (q.lx R Y').inv = (q.lx R Y).inv ≫ Km (𝟙 _) b := by
  rw [← cancel_epi (q.lx R Y).hom, lx_nat_assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

@[reassoc]
private lemma swap (a : X ⟶ X') (b : Y ⟶ Y') :
    Km a (𝟙 _) ≫ Km (𝟙 X') b = Km (𝟙 _) b ≫ Km a (𝟙 Y') := by
  simp [map_map R q]

abbrev outbound (f : Ko X H ⟶ Ko D Y) (a : Ur ⟶ H) (b : D ⟶ Ul) :
    Lo X ⟶ Ro Y :=
  q.fromX R X a ≫ f ≫ q.toY R Y b

abbrev inbound (g : Ko D Y ⟶ Ko X H) (a : Ul ⟶ D) (b : H ⟶ Ur) :
    Ro Y ⟶ Lo X :=
  q.fromY R Y a ≫ g ≫ q.toX R X b

lemma outbound_square {f : Ko X H ⟶ Ko D Y} {f' : Ko X' H ⟶ Ko D Y'}
    {s : X' ⟶ X} {t : Y' ⟶ Y}
    (h : Km s (𝟙 _) ≫ f = f' ≫ Km (𝟙 _) t)
    (a : Ur ⟶ H) (b : D ⟶ Ul) :
    Lm s ≫ outbound R q f a b = outbound R q f' a b ≫ Rm t := by
  unfold outbound Couple.fromX Couple.toY
  simp only [Category.assoc]
  rw [lx_nat, rx_inv_assoc, swap_assoc, swap_assoc R q b,
    ← Category.assoc _ f, h, Category.assoc]

lemma inbound_post (g : Ko D Y ⟶ Ko X H) (a : Ul ⟶ D) (b : H ⟶ Ur) (s : X ⟶ X') :
    inbound R q g a b ≫ Lm s = inbound R q (g ≫ Km s (𝟙 _)) a b := by
  unfold inbound Couple.toX
  simp only [Category.assoc]
  rw [rx_nat, swap_assoc]

lemma inbound_pre (t : Y' ⟶ Y) (g : Ko D Y ⟶ Ko X H) (a : Ul ⟶ D) (b : H ⟶ Ur) :
    Rm t ≫ inbound R q g a b = inbound R q (Km (𝟙 _) t ≫ g) a b := by
  unfold inbound Couple.fromY
  simp only [Category.assoc]
  rw [lx_inv_assoc, swap_assoc]

lemma inbound_sub (g g' : Ko D Y ⟶ Ko X H) (a : Ul ⟶ D) (b : H ⟶ Ur) :
    inbound R q (g - g') a b = inbound R q g a b - inbound R q g' a b := by
  unfold inbound
  rw [Preadditive.sub_comp, Preadditive.comp_sub]

lemma inbound_K (s : D ⟶ X) (t : Y ⟶ H) (a : Ul ⟶ D) (b : H ⟶ Ur) :
    inbound R q (Km s t) a b = Rm t ≫ inbound R q (Km s (𝟙 _)) a b := by
  rw [inbound_pre, map_map, Category.id_comp, Category.comp_id]

/-! ## The round identity -/

@[reassoc]
private lemma seam (t : Y ⟶ Y') (p : D ⟶ Ul) (i : Ul ⟶ D) :
    q.toY R Y p ≫ Rm t ≫ q.fromY R Y' i = Km (p ≫ i) t := by
  unfold Couple.toY Couple.fromY
  rw [Category.assoc, lx_inv_assoc, Iso.hom_inv_id_assoc]
  rw [map_map_assoc, map_map, Category.comp_id, Category.id_comp, Category.comp_id]

private def slotL (D : RawOver (q.left R)) (t : Y ⟶ Y') :
    (D ⟶ D) →+ (Ko D Y ⟶ Ko D Y') :=
  ⟨⟨fun a => Km a t, Kronecker.map_zero₁ ..⟩, fun a b => (q.K R).map_add₁ a b t⟩

private lemma sum_seam {n : ℕ} (F : Factor D Ul n) (t : Y ⟶ Y') :
    (∑ j, Km (F.out j ≫ F.inn j) t) = Km (𝟙 D) t :=
  (map_sum (slotL R q D t) (fun j => F.out j ≫ F.inn j) _).symm.trans
    (congrArg (slotL R q D t) F.total)

private def slotR (s : X ⟶ X') :
    (Ur ⟶ Ur) →+ (Lo X ⟶ Lo X') where
  toFun b := (q.rx R X).inv ≫ Km s b ≫ (q.rx R X').hom
  map_zero' := by simp
  map_add' _ _ := by rw [Kronecker.map_add₂, Preadditive.add_comp, Preadditive.comp_add]

private lemma slotR_id (s : X ⟶ X') : slotR R q s (𝟙 _) = Lm s := by
  change (q.rx R X).inv ≫ _ ≫ _ = _
  rw [←rx_nat, Iso.inv_hom_id_assoc]

/-- The round-trip through a single color. -/
private lemma loop_one
    {f : Ko X H ⟶ Ko D Y} {g : Ko D Y' ⟶ Ko X' H} {t : Y ⟶ Y'}
    {s : X ⟶ X'} {t' : H ⟶ H}
    (trip : f ≫ Km (𝟙 _) t ≫ g = Km s t')
    {n : ℕ} (F : Factor D Ul n) (a : Ur ⟶ H) (b : H ⟶ Ur) :
    ∑ j, outbound R q f a (F.out j) ≫ Rm t ≫ inbound R q g (F.inn j) b =
      slotR R q s (a ≫ t' ≫ b) := by
  calc
    _ = q.fromX R X a ≫ (f ≫ Km (𝟙 _) t ≫ g) ≫ q.toX R X' b := by
      rw [← sum_seam R q F t]
      unfold outbound inbound
      simp only [Category.assoc, seam_assoc R q, Preadditive.sum_comp,
        Preadditive.comp_sum]
    _ = _ := by
      rw [trip]
      unfold Couple.fromX Couple.toX
      rw [Category.assoc, map_map_assoc, map_map_assoc, Category.id_comp,
        Category.comp_id, Category.assoc]
      rfl

/-- Sum over colors and the retract on the x side. -/
lemma round_trip
    {f : Ko X H ⟶ Ko D Y} {g : Ko D Y' ⟶ Ko X' H} {t : Y ⟶ Y'}
    {s : X ⟶ X'} {t' : H ⟶ H}
    (trip : f ≫ Km (𝟙 _) t ≫ g = Km s t')
    {n : ℕ} (F : Factor D Ul n)
    {Z : Type} [Fintype Z] {a : Z → (Ur ⟶ H)} {b : Z → (H ⟶ Ur)}
    (w : ℕ) (mask : ∑ i, a i ≫ t' ≫ b i = w • 𝟙 _) :
    ∑ i, ∑ j, outbound R q f (a i) (F.out j) ≫ Rm t ≫
      inbound R q g (F.inn j) (b i) = w • Lm s := by
  simp_rw [loop_one R q trip F]
  rw [← map_sum, mask, map_nsmul, slotR_id]

/-- Uncolored and untwisted specialization (impulse). -/
lemma round_simple (s : X ⟶ X') {m n : ℕ} (F : Factor X Ul n) (G : Factor Ur H m) :
    ∑ i, ∑ j, outbound R q (𝟙 _) (G.out i) (F.out j) ≫
      inbound R q (Km s (𝟙 _)) (F.inn j) (G.inn i) = Lm s := by
  have h : 𝟙 _ ≫ Km (𝟙 _) (𝟙 _) ≫ Km s (𝟙 H) = Km s (𝟙 H) := by simp
  have mask : ∑ i, G.out i ≫ 𝟙 _ ≫ G.inn i = (1 : ℕ) • 𝟙 _ := by simp [G.total]
  simpa using round_trip R q h F 1 mask

end

/-! ## Pricing -/

variable {I J : Type} {b : Budget I}

section

variable (R : Realization) (q : I → Couple)
  {X X' D : ∀ i, RawOver ((q i).left R)}
  {Y Y' H : ∀ i, RawOver ((q i).right R)}

lemma good_kn {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Y i ⟶ Y' i}
    (hf : R.plot.GoodOver b f) (hg : R.plot.GoodOver b g) :
    R.plot.GoodOver b (fun i => ((q i).K R).map (f i) (g i)) :=
  Plot.Good.kron hf hg

lemma good_rx (h : R.plot.GoodOver b (fun i => 𝟙 (X i))) :
    R.plot.GoodOver b (fun i => ((q i).rx R (X i)).hom) ∧
    R.plot.GoodOver b (fun i => ((q i).rx R (X i)).inv) :=
  good_label (fun i => ((q i).K R).runit ((q i).L R) (X i))
    (h.enlarge (fun i => ((q i).cross R).left))

lemma good_lx (h : R.plot.GoodOver b (fun i => 𝟙 (Y i))) :
    R.plot.GoodOver b (fun i => ((q i).lx R (Y i)).hom) ∧
    R.plot.GoodOver b (fun i => ((q i).lx R (Y i)).inv) :=
  good_label (fun i => ((q i).K R).lunit ((q i).R' R) (Y i))
    (h.enlarge (fun i => ((q i).cross R).right))

lemma good_outbound
    {f : ∀ i, ((q i).K R).obj (X i) (H i) ⟶ ((q i).K R).obj (D i) (Y i)}
    {a : ∀ i, (q i).R₁ R ⟶ H i} {z : ∀ i, D i ⟶ (q i).L₁ R}
    (hx : R.plot.GoodOver b (fun i => 𝟙 (X i))) (hy : R.plot.GoodOver b (fun i => 𝟙 (Y i)))
    (hf : R.plot.GoodOver b f) (ha : R.plot.GoodOver b a) (hz : R.plot.GoodOver b z) :
    R.plot.GoodOver b (fun i => outbound R (q i) (f i) (a i) (z i)) :=
  ((good_rx R q hx).2.comp (good_kn R q hx ha)).comp
    (hf.comp ((good_kn R q hz hy).comp (good_lx R q hy).1))

lemma good_inbound
    {f : ∀ i, ((q i).K R).obj (D i) (Y i) ⟶ ((q i).K R).obj (X i) (H i)}
    {a : ∀ i, (q i).L₁ R ⟶ D i} {z : ∀ i, H i ⟶ (q i).R₁ R}
    (hy : R.plot.GoodOver b (fun i => 𝟙 (Y i))) (hx : R.plot.GoodOver b (fun i => 𝟙 (X i)))
    (hf : R.plot.GoodOver b f) (ha : R.plot.GoodOver b a) (hz : R.plot.GoodOver b z) :
    R.plot.GoodOver b (fun i => inbound R (q i) (f i) (a i) (z i)) :=
  ((good_lx R q hy).2.comp (good_kn R q ha hy)).comp
    (hf.comp ((good_kn R q hx hz).comp (good_rx R q hx).1))

end

/-! ## Amplification -/

variable {A : Type*} [Ring A] {L : Plot A} {X Y Z : I → Raw A} {S : Subring A}

abbrev Cheap (L : Plot A) (b : Budget I) (f : ∀ i, X i ⟶ Y i) :=
  L.Good b (fun i => (f i).matrix)

namespace Cheap

variable {f f' : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma chain (hf : Cheap L b f) (hg : Cheap L b g) :
    Cheap L b (fun i => f i ≫ g i) :=
  hg.mul hf

lemma pull (hf : Cheap L b f) (r : J → I) :
    Cheap L (b.comp r) (fun j => f (r j)) :=
  hf.comp r

lemma minus (hf : Cheap L b f) (hf' : Cheap L b f') :
    Cheap L b (fun i => f i - f' i) :=
  hf.sub hf'

end Cheap

abbrev amp (S : Subring A) (m : BSD.Shape) := RawOver.forget S ⋙ Raw.copies m

lemma amp_over (m : BSD.Shape) {U V : RawOver S} (f : U ⟶ V) :
    ((amp S m).map f).over S :=
  Raw.sumMap_over fun _ => f.raw_over

lemma amp_cheap (m : BSD.Shape) {S : I → Subring A} {U V : ∀ i, RawOver (S i)}
    {f : ∀ i, U i ⟶ V i} (hf : L.GoodOver b f) :
    Cheap L b (fun i => (amp (S i) m).map (f i)) :=
  Plot.good_copies (b.room m) (fun i => (f i).raw) hf

end BSD.P3.Odd.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
