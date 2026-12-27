module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ambi.Slope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDNoeth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC

/-!
# The diagonal correspondence on a ruler
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

namespace Ambi

variable {W : Land} {a b : W ⟶ X} {i : X ⟶ W}

section Cross

/-!
For a closed immersion `i` along which `a` and `b` agree, we set up
a crossing map from U ⊙ a*A to (R i U) ⊙ b*A. The latter
is a pushforward thanks to the projection formula for the closed immersion;
the crossing map simply corresponds to an identity after restricting
along i.
-/

variable {A B : Box X} (c : Cl i) (w : i ≫ a = i ≫ b)

include c in
private theorem cart (p : Nat.Primes) (T : Box W) :
    Cart i (A := R i (U p X) ⊙[p] T) (rev i (U p X) ▷[p] pull i T) :=
  (cartR i _).project_right c.ft (fun _ _ _ _ _ _ _ sq => bc_thin sq c.thin _) T

private def cross (p : Nat.Primes) (A : Box X) :
    U p W ⊙[p] pull a A ⟶ (R i (U p X) ⊙[p] pull b A) :=
  (cart c p _).lift (U p X ◁[p] reindex w A)

private theorem deg_cross (p : Nat.Primes) (A : Box X) : Deg 0 (cross c w p A) :=
  (cart c p _).deg_lift₀ ((deg_reindex w A).whiskerLeft p _)

@[reassoc] private theorem cross_fac (p : Nat.Primes) (A : Box X) :
    pb i (cross c w p A) ≫ (rev i (U p X) ▷[p] pull i (pull b A)) =
      U p X ◁[p] reindex w A :=
  (cart c p _).lift_fac _

@[reassoc] private theorem cross_nat (p : Nat.Primes) (u : A ⟶ B) :
    (U p W ◁[p] pb a u) ≫ cross c w p B =
      cross c w p A ≫ (R i (U p X) ◁[p] pb b u) := by
  apply (cart c p _).ext
  erw [pb_comp, pb_comp, pb_whiskerLeft, pb_whiskerLeft,
    Category.assoc, Category.assoc, cross_fac,
    ← exchange_left (deg_rev ..), cross_fac_assoc,
    pb_pb, pb_pb, ← whiskerLeft_comp, ← whiskerLeft_comp, pb_reindex_comm]
  rfl

private theorem cross_pull (p : Nat.Primes) (A : Box X)
    (r : pull a A ⟶ pull b A) (h : pb i r = reindex w A) :
    cross c w p A = (U p W ◁[p] r) ≫ (runit i (U p W) ▷[p] pull b A) := by
  apply (cart c p _).ext
  erw [cross_fac, pb_comp, pb_whiskerLeft, pb_whiskerRight, h,
    Category.assoc, ← whiskerRight_comp, pb_runit_rev, whiskerRight_id, Category.comp_id]
  rfl

end Cross

variable {f : X ⟶ Y} {x : X ⟶ ruler}

/-- Finding a supported class for the sum of the hyperplane classes. -/
private theorem support (hf : IsRuler f x) (sq : PB a b f f) (v : W.Inv p) :
    ∃ (i : X ⟶ W), Cl i ∧ i ≫ a = i ≫ b ∧
      ∃ s : R i (U p X) ⟶ Tate v 1, Deg 2 s ∧
        runit i (U p W) ≫ s = light v (a ≫ x) + light v (b ≫ x) := by
  obtain ⟨i,ia,ib⟩ := sq.exists_lift (𝟙 X) (𝟙 X) rfl
  have c : Cl i := .of_comp (by rw [ia]; exact Cl.id _) ((hf.bc sq.flip).proper.sepMap)
  obtain ⟨V,j,hj,h⟩ := c.complement
  have hn : ∀ t : V.Pt, x (a (j t)) ≠ x (b (j t)) := by
    intro t ht
    have hab := hf.pb.pt_ext ht (sq.apply _)
    have : j t ∈ Set.range j := ⟨t,rfl⟩
    rw [h] at this
    apply this
    refine ⟨a (j t), sq.pt_ext ?_ ?_⟩
    · change (i ≫ a) (a (j t)) = _
      rw [ia]
      rfl
    · change (i ≫ b) (a (j t)) = _
      rw [ib]
      exact hab
  refine ⟨i,c,ia.trans ib.symm,
    loc_desc_deg hj c (by rw [h, compl_compl]) ((deg_light ..).add (deg_light ..)) ?_⟩
  rw [map_add, pb_light, pb_light, light, light]
  erw [← map_add (cOne (v.pull j)), ruler.cancel _ _ hn, map_zero]

/-- A natural transformation across the product of two rulers,
acting by the sum of hyperplane classes on pulled-back objects. -/
structure Diagonal (v : X.Inv p) (x : X ⟶ ruler) (sq : PB a b f f) where
  δ {A : Box X} : Primary p A → (pull a A ⟶ pull b (twist v 1 A))
  deg {A : Box X} (h : Primary p A) : Deg 2 (δ h)
  nat {A B : Box X} (h : Primary p A) (k : Primary p B) (z : A ⟶ B) :
    pb a z ≫ δ k = δ h ≫ pb b (Tate v 1 ◁[p] z)
  base {C : Box Y} (k : Primary p (pull f C)) :
    δ k = reindex sq.w C ≫
      (ray (v.pull b) (a ≫ x) (k.pull b) + ray (v.pull b) (b ≫ x) (k.pull b))

theorem diagonal (v : X.Inv p) (hf : IsRuler f x) (sq : PB a b f f) :
    Nonempty (Diagonal v x sq) := by
  obtain ⟨i,c,w,s,ds,hs⟩ := support hf sq (v.pull b)
  refine ⟨⟨fun {A} h => openUnit (h.pull a) ≫ cross c w p A ≫ (s ▷[p] pull b A),
    fun h => (deg_openUnit _).compL ((deg_cross ..).compL (ds.whiskerRight p _)),
    fun {A B} h k z => ?_, fun {C} k => ?_⟩⟩
  · erw [← open_natural_assoc (h.pull a) (k.pull a), cross_nat_assoc, pb_whiskerLeft,
      Category.assoc, Category.assoc, exchange_two ds]
  · have hw : pb i (reindex sq.w C) = reindex w (pull f C) := by
      rw [pb_reindex, reindex_pull]
    erw [cross_pull c w p _ _ hw, Category.assoc, open_natural_assoc _ (k.pull b),
      ← whiskerRight_comp, hs, map_add, Preadditive.comp_add]
    rfl

variable {sq : PB a b f f}

namespace Diagonal

variable (v : Y.Inv p) {C : Box Y}

/-- Coefficient along `b` (first hyperplane). -/
private theorem slopeL (d : Diagonal (v.pull f) x sq) (c : Primary p (pull f C)) :
    Slope (v.pull f) b (a ≫ x) c
      (reindex sq.w.symm C ≫ d.δ c) (𝟙 (pull f C)) := by
  erw [d.base c, ← Category.assoc, reindex_trans, reindex_refl, Category.id_comp,
    ← pb_ray b (v.pull f) x c]
  exact Slope.ray_add _

/-- Coefficient along `a` (second hyperplane). -/
private theorem slopeR (d : Diagonal (v.pull f) x sq) (c : Primary p (pull f C)) :
    Slope (v.pull f) a (b ≫ x) c
      (d.δ c ≫ reindex sq.w.symm (twist v 1 C)) (𝟙 (pull f C)) := by
  erw [d.base c, reindex_twist v sq.w.symm, Category.assoc, Preadditive.add_comp,
    ray_natural _ _ _ (c.pull a), ray_natural _ _ _ (c.pull a), ← Preadditive.comp_add,
    ← Category.assoc, reindex_trans, reindex_refl, Category.id_comp, add_comm, ← pb_ray a (v.pull f) x c]
  exact Slope.ray_add _

end Diagonal

/-!
We apply the diagonal and slope computations to `e`, cartesian over the ruler.
This gives existence and detection on arrows in the dual direction.
-/

variable (v : Y.Inv p) {A : Box X} {B : Box Y} {e : pull f B ⟶ A}

/-- The two components of the argument, comparing one or the
other coefficient. -/
theorem both (hf : IsRuler f x) (h : Primary p A) (ce : Cart f e) :
    (∃ η : A ⟶ pull f (twist v 1 B), Deg 2 η ∧
      Slope v f x (ce.primary h) (e ≫ η) (𝟙 B)) ∧
    (∀ (D : Box Y), Primary p (pull f D) → ∀ z : A ⟶ pull f D,
      (∃ t, e ≫ z = pb f t) → z = 0) := by
  obtain ⟨W,b,a,sq'⟩ := hf.ft.pb f
  let sq := sq'.flip
  obtain ⟨d⟩ := diagonal (v.pull f) hf sq
  let T := Tate (v.pull f) 1
  let K := twist v 1 B
  have g := (bc_isP v hf.isP sq' (primary_twist (v.pull f) 1 A)).cart (ce.twist v 1)
  let η : A ⟶ pull f K := g.lift (d.δ h)
  -- Fac characterizes the candidate dual unit.
  have fac : pb a η ≫ reindex sq.w K ≫ pb b (T ◁[p] e) = d.δ h := g.lift_fac _
  have fac' : shiftCocart sq.w η ≫ pb b (T ◁[p] e) = d.δ h := by
    rw [shiftCocart_apply, Category.assoc]
    exact fac
  constructor
  · refine ⟨η,g.deg_lift₀ (d.deg h),?_⟩
    have c := ce.primary h
    obtain ⟨β,hβ⟩ := exists_slope v hf c (e ≫ η)
    suffices β = 𝟙 B from this ▸ hβ
    apply ce.ext
    have l := (hβ.shift sq.w).post h e
    have r := (d.slopeL v (c.pull f)).post h e
    erw [Category.assoc, fac', shiftCart_apply, Category.assoc,
      d.nat (c.pull f) h e, ← Category.assoc] at l
    rw [pb_id]
    exact l.unique (hf.bc sq) r
  · rintro D c z ⟨t,ht⟩
    -- Compare the slopes `z` and `0`.
    have l := (d.slopeR v c).pre z
    erw [Category.comp_id, ← Category.assoc, d.nat h c z, ← fac,
      Category.assoc (pb a η), Category.assoc (reindex sq.w K), ← pb_comp,
      ← whiskerLeft_comp, ht, ← pb_whiskerLeft (A := Tate v 1) f t,
      pb_pb b f (Tate v 1 ◁[p] t), ← pb_reindex_comm sq.w (Tate v 1 ◁[p] t), Category.assoc,
      Category.assoc, reindex_trans, reindex_refl, Category.comp_id,
      ← pb_pb a f (Tate v 1 ◁[p] t), ← pb_comp] at l
    exact l.unique (hf.bc sq') (Slope.bare _)

variable {C : Box Y} {v}

private theorem detect (hf : IsRuler f x) (h : Primary p A) (ce : Cart f e)
    {z z' : A ⟶ pull f (twist v 1 C)} {β : B ⟶ C} {c : Primary p C}
    (m : Slope v f x c (e ≫ z) β) (n : Slope v f x c (e ≫ z') β) : z = z' := by
  rw [← sub_eq_zero]
  apply (both v hf h ce).2 _ ((primary_twist v 1 C).pull f)
  rw [Preadditive.comp_sub]
  exact m.diff n

/-- The two adjunctions together, normalized by a slope. -/
structure Span (v : Y.Inv p) (x : X ⟶ ruler) (e : pull f B ⟶ A)
    (η : A ⟶ pull f (twist v 1 B)) : Prop where
  frame : IsRuler f x
  primary : Primary p A
  cart : Cart f e
  deg : Deg 2 η
  slope : Slope v f x (cart.primary primary) (e ≫ η) (𝟙 B)

theorem span (v : Y.Inv p) (hf : IsRuler f x) (h : Primary p A) (ce : Cart f e) :
    ∃ η, Span v x e η :=
  let ⟨η,d,s⟩ := (both v hf h ce).1
  ⟨η,hf,h,ce,d,s⟩

namespace Span

variable {η : A ⟶ pull f (twist v 1 B)}

private theorem test (s : Span v x e η) (c : Primary p C) (β : B ⟶ C) :
    Slope v f x c (e ≫ η ≫ pb f (Tate v 1 ◁[p] β)) β := by
  have g := s.slope.post c β
  rw [Category.assoc, Category.id_comp] at g
  exact g

theorem cocart (s : Span v x e η) : Cocart f η 2 := by
  refine cocart_of_twist v 1 (primary_twist v 1 B) s.primary s.deg ?_
  intro C c
  rw [← Function.Bijective.of_comp_iff _ (twist_bijective v 1 (s.cart.primary s.primary) c)]
  constructor
  · intro β β' h
    dsimp only [Function.comp_apply] at h
    apply (s.test c β).unique s.frame
    rw [h]
    exact s.test c β'
  · intro z
    obtain ⟨β,hβ⟩ := exists_slope v s.frame c (e ≫ z)
    exact ⟨β,detect s.frame s.primary s.cart (s.test c β) hβ⟩

theorem natural {A' : Box X} {e' : pull f C ⟶ A'} {η' : A' ⟶ pull f (twist v 1 C)}
    (s : Span v x e η) (r : Span v x e' η') {u : B ⟶ C} {g : A ⟶ A'}
    (t : pb f u ≫ e' = e ≫ g) :
    η ≫ pb f (Tate v 1 ◁[p] u) = g ≫ η' := by
  apply detect s.frame s.primary s.cart (s.test (r.cart.primary r.primary) u)
  have n := r.slope.pre u
  rw [← Category.assoc, t, Category.assoc, Category.comp_id] at n
  exact n

theorem shift {V : Land} {i : W ⟶ X} {q : W ⟶ V} {j : V ⟶ Y}
    (s : Span v x e η) (sq : PB i q f j) :
    Span (v.pull j) (i ≫ x) (shiftCart sq.w e) (shiftCocart sq.w η) where
  frame := s.frame.bc sq
  primary := s.primary.pull i
  cart := (bc_isP v s.frame.isP sq s.primary).cart s.cart
  deg := s.deg.shiftCocart _
  slope := by
    have h := s.slope.shift sq.w
    rw [pb_id] at h
    exact h

end Span
end Ambi

/-! ## Applications: base change and finiteness -/

namespace Ambi

open Function

variable {V W : Land} {i : W ⟶ X} {g : W ⟶ V} {f : X ⟶ Y} {j : V ⟶ Y}
variable {A : Box X} {B : Box Y} {C : Box V} {D : Box Y}

/-- Two base change tests equivalent by adjunction. -/
private theorem mates (h : i ≫ f = g ≫ j)
    {e : pull f B ⟶ A} (c : Cart f e)
    {u : C ⟶ pull j D} {k : ℤ} (d : Cocart j u k) :
    Bijective (fun z : C ⟶ pull j B => pb g z ≫ shiftCart h e) ↔
      Bijective (fun w : pull f D ⟶ A => shiftCocart h.symm u ≫ pb i w) := by
  rw [← Bijective.of_comp_iff _ (d.bij B), ← Bijective.of_comp_iff _ (c.bij D)]
  apply iff_of_eq
  congr 1
  ext
  dsimp only [Function.comp_apply]
  rw [cross_bc, shiftCocart_pb, pb_comp, Category.assoc]

/-- Base change by ruler. -/
private theorem bc_byP (v : Y.Inv p) (hj : IsP j) (sq : PB i g f j)
    (a : Primary p A) :
    BC sq.w A := by
  rw [bc_iff_rev]
  apply cart_of_primary ((a.R f).pull j) (a.pull i) ((deg_rev ..).shiftCart sq.w)
  intro C c
  obtain ⟨x,hx⟩ := hj
  obtain ⟨u,s⟩ := span v hx c (cartR j C)
  exact (mates sq.w (cartR f A) s.cocart).mpr ((s.shift sq.flip).cocart.bij A)

private theorem bc_byChart {m : ℕ} (v : Y.Inv p) (hj : Chart m j) (sq : PB i g f j)
    (a : Primary p A) :
    BC sq.w A := by
  induction m generalizing X Y with
  | zero => exact bc_et sq hj.et A
  | succ m ih =>
    obtain ⟨P,j₂,j₁,h₂,h₁,rfl⟩ := hj.stepP
    obtain ⟨U,h,i₂,pb⟩ := h₂.ft.pb f
    obtain ⟨i₁,rfl,w⟩ := pb.flip.exists_lift i (g ≫ j₁) sq.w
    exact (ih (v.pull j₂) h₁ (sq.of_right w pb.flip) (a.pull i₂)).paste_horiz
      (bc_byP v h₂ pb.flip a)

theorem smooth (v : Y.Inv p) (hj : SM j) (sq : PB i g f j)
    (a : Primary p A) :
    BC sq.w A := by
  apply (deg_bcMap sq.w A).iso_of_Hmap
  intro x
  obtain ⟨U,t,m,h,⟨y,rfl⟩,ch,-⟩ := hj.chart x
  obtain ⟨S,r,s,pb⟩ := h.et.ft.pb g
  have := (bc_et pb.flip h.et (pull i A)).isIso
  have h := (bc_byChart v ch (pb.flip.paste_horiz sq) a).isIso
  rw [bcMap_horiz pb.flip.w sq.w, isIso_comp_right_iff] at h
  rw [← Hmap_pb_apply]
  exact bij_Hmap ..

theorem cocart_smooth {k : ℤ} {u : C ⟶ pull j D} (d : Cocart j u k)
    (v : Y.Inv p) (hj : SM j) (sq : PB g i j f) (c : Primary p C) (z : Primary p D) :
    Cocart i (shiftCocart sq.w u) k := by
  refine cocart_of_primary (z.pull f) (c.pull g) (d.deg.shiftCocart _) (fun A a => ?_)
  exact (mates sq.w.symm (cartR f A) d).mp ((smooth v hj sq.flip a).cart (cartR f A) |>.bij C)

theorem finite_push (v : Y.Inv p) (hf : IsP f) (a : Primary p A)
    (n : DNoeth A) : DNoeth (R f A) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨η,s⟩ := span v hx a (cartR f A)
  exact (dNoeth_twist_iff v 1 (a.R f)).mp (s.cocart.dNoeth n)

end Ambi
end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
