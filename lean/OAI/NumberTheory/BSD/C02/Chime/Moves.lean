module

public import OAI.NumberTheory.BSD.C02.Chime.Defs
public import OAI.NumberTheory.RankCircuits.Bose.Motion

/-! ## Moving and interpolating bells -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Bell

open Transcendence.Tensor RankCircuits RankCircuits.Bose ExtendedRiemannHypothesis Filter WireGeometry
open scoped Classical

variable {p : Nat.Primes} {A B C : Type}


lemma dev_ext {X : Type} {l m : Layout Site X} (h : l = m) {f : X → A} {w : X → ℝ}
    {hl hm hl' hm'} :
    (⟨⟨X,l,w,hl,f⟩,hl'⟩ : Dev A) = ⟨⟨X,m,w,hm,f⟩,hm'⟩ := by cases h; rfl

/-! ### Changes of sites -/

abbrev Dev.move (f : Site → Site) (x : Dev A) : Dev A :=
  ⟨⟨x.X, x.loc.map f, x.w, x.isScore.map _, x.val⟩,
   by change (x.loc.map f).supp.Finite; rw [Layout.supp_map]; exact x.few.image _⟩

lemma Dev.move_id (x : Dev A) : x.move id = x := dev_ext (Layout.map_id _)

lemma Dev.move_move (f g : Site → Site) (x : Dev A) :
    (x.move f).move g = x.move (g ∘ f) := dev_ext (Layout.map_comp ..).symm

lemma Dev.move_joins (f) (x : Dev A) (y : Dev B) (g : A → B → C) :
    (x.joins y g).move f = (x.move f).joins (y.move f) g := dev_ext (Layout.map_prod ..)

lemma Dev.move_atom (f) {X : Type} (s) (w : X → ℝ) (a : X → A) :
    (atom s w a).move f = atom (f s) w a := dev_ext (Layout.map_atom ..)

lemma loc_unit (l m : Layout Site Unit) : l = m := by
  ext s ⟨⟩ ⟨⟩; exact iff_of_true (l.refl ..) (m.refl ..)

section

variable [CommRing A] [Algebra (Cp p) A]
variable (f : Site ≃ Site) (hf : ∀ s t, rho (f s) (f t) = rho s t)

include hf in
lemma Cmp.move {x y : ℕ+ → Dev A} (h : Cmp p x y) :
    Cmp p (fun t => (x t).move f) (fun t => (y t).move f) := by
  intro ε he
  filter_upwards [h ε he] with t k P r
  let Q : Rate p t := ⟨_, _, P.P.pull f, P.val, fun s t => by simp [P.metric,hf]⟩
  let v := r.move f.symm
  have rv : v.move f = r := by simp [v, Dev.move_move, Dev.move_id]
  have eq (z : Dev A) : P.bill r (z.move f) = Q.bill v z := by
    let d := v.joins z (fun a b => a b)

    rw [← rv]
    change ((v.move f).joins (z.move f) (fun a b => a b)).price P.P = _
    rw [← Dev.move_joins]
    have g : P.P.Extends f Q.P := fun _ _ => rfl
    exact g.sector d.few d.isScore d.val
  rw [eq,eq]
  exact k Q v

def move : Bell p A →*o Bell p A where
  toFun := Quotient.map (fun x t => (x t).move f)
    (fun _ _ h => ⟨h.1.move f hf,h.2.move f hf⟩)
  monotone' := by
    intro x y
    induction x using induction
    induction y using induction
    exact fun h => Cmp.move f hf h
  map_one' := congrArg (mk p) (funext fun _ => dev_ext (loc_unit ..))
  map_mul' := induction fun _ => induction fun _ =>
    congrArg (mk p) (funext fun _ => Dev.move_joins ..)

lemma move_mk (x) :
    move f hf (mk p x) = mk p (fun t => Dev.move f (x t) : ℕ+ → Dev A) := rfl

@[simp] lemma move_cashes (a) :
    move f hf (cashes a : Bell p A) = cashes a :=
  congrArg (mk p) (funext fun _ => dev_ext (loc_unit ..))

@[simp] lemma move_cash (a) :
    move f hf (cash a : Bell p A) = cash a := move_cashes ..

lemma move_send [CommRing B] [Algebra (Cp p) B] (g : A →ₐ[Cp p] B) (x : Bell p A) :
    move f hf (send g x) = send g (move f hf x) := by induction x using induction; rfl

lemma move_move (g : Site ≃ Site) (hg) (k : Site ≃ Site) (hk)
    (eq : ∀ s, g (f s) = k s) (x : Bell p A) :
    move g hg (move f hf x) = move k hk x := by
  induction x using induction
  simp only [move_mk,Dev.move_move, show g ∘ f = (k : Site → Site) from funext eq]

lemma move_id (hi : ∀ s, f s = s) (x : Bell p A) : move f hf x = x := by
  induction x using induction
  simp only [move_mk, show (f : Site → Site) = id from funext hi, Dev.move_id]

end

/-! ### Interpolation at fixed coefficients

A `Path` is a common record on three devices witnessing a mixed placement.
This is like `Truck` in `RankCircuits.Aero.Convoy`, here without changing
the ambient space. `Mix` includes relaxation and approximate realization.
-/

variable {u : ℝ}

abbrev Mid (u : ℝ) (x y z : Site) := Between rho x y z u

lemma mid_self (x : Site) : Mid u x x x := by simp [Mid, Between, rho]

structure Road (u : ℝ) where
  x : Site
  y : Site
  z : Site
  mid : Mid u x y z

abbrev panel {I X : Type} (l : Layout I X) (hl : l.supp.Finite) (f : X → A)
    (v : I → Site) (a : X → ℝ) (ha : l.IsScore a) : Dev A :=
  ⟨⟨X, l.map v, a, ha.map _, f⟩,
   by change (l.map v).supp.Finite; rw [Layout.supp_map]; exact hl.image _⟩

inductive Path (u : ℝ) : Dev A → Dev A → Dev A → Prop where
  | mk {X : Type} (l : Layout (Road u) X) (hl : l.supp.Finite) (f : X → A)
      (a b c : X → ℝ) (ha : l.IsScore a) (hb : l.IsScore b) (hc : l.IsScore c)
      (hm : ∀ x, c x ≤ (1-u) * a x + u * b x) :
      Path u (panel l hl f Road.x a ha) (panel l hl f Road.y b hb) (panel l hl f Road.z c hc)

section
variable {x y z : Dev A}

private lemma trEq {α : Type*} (f : α → α → α → Prop) {a b c d e f'} (h : a=d) (i : b=e) (j : c=f') :
    f a b c = f d e f' := by rw [h,i,j]

lemma Path.of {I X : Type} (l : Layout I X) (hl : l.supp.Finite) (f : X → A)
    (r s t : I → Site) (hm : ∀ i, Mid u (r i) (s i) (t i))
    (a b c : X → ℝ) (ha : l.IsScore a) (hb : l.IsScore b) (hc : l.IsScore c)
    (hw : ∀ x, c x ≤ (1-u) * a x + u * b x) :
    Path u (panel l hl f r a ha) (panel l hl f s b hb) (panel l hl f t c hc) := by
  let g : I → Road u := fun i => ⟨r i, s i, t i, hm i⟩
  have hh : (l.map g).supp.Finite := by rw [Layout.supp_map]; exact hl.image _
  have h := Path.mk _ hh f a b c (ha.map g) (hb.map g) (hc.map g) hw
  exact (trEq (Path u) (dev_ext (Layout.map_comp _ g Road.x).symm)
    (dev_ext (Layout.map_comp _ g Road.y).symm)
    (dev_ext (Layout.map_comp _ g Road.z).symm)).mp h

lemma Path.refl (x : Dev A) : Path u x x x := by
  rw [← x.move_id]
  exact Path.of x.loc x.few x.val id id id (fun _ => mid_self _)
    _ _ _ x.isScore x.isScore x.isScore (fun _ => by linarith)

lemma Path.atom {X : Type} {r s t} (hm : Mid u r s t) (f : X → A)
    {a b c : X → ℝ} (hw : ∀ x, c x ≤ (1-u) * a x + u * b x) :
    Path u (Dev.atom r a f) (Dev.atom s b f) (Dev.atom t c f) := by
  let g : Road u := ⟨r,s,t,hm⟩
  have h := Path.mk (Layout.atom g X) ((Set.finite_singleton g).subset (Layout.supp_atom ..))
    f a b c (Layout.isScore_atom ..) (Layout.isScore_atom ..) (Layout.isScore_atom ..) hw
  exact (trEq (Path u) (dev_ext (Layout.map_atom ..))
    (dev_ext (Layout.map_atom ..)) (dev_ext (Layout.map_atom ..))).mp h

lemma Path.maps (h : Path u x y z) (f : A → B) :
    Path u (x.maps f) (y.maps f) (z.maps f) := by
  cases h with | mk _ hl _ _ _ _ ha hb hc hw =>
    exact Path.mk _ hl _ _ _ _ ha hb hc hw

lemma Path.plus (h : Path u x y z) {a b c : ℝ} (he : c ≤ (1-u)*a + u*b) :
    Path u (x.plus a) (y.plus b) (z.plus c) := by
  cases h with | mk _ hl _ _ _ _ ha hb hc hw =>
    exact Path.mk _ hl _ _ _ _ (ha.add (.const _ _)) (hb.add (.const _ _)) (hc.add (.const _ _))
      (fun i => by linarith [hw i])

lemma Path.joins {r s t : Dev B} (h : Path u x y z) (i : Path u r s t)
    (f : A → B → C) :
    Path u (x.joins r f) (y.joins s f) (z.joins t f) := by
  cases h with | mk l hl v _ _ _ ha hb hc hw =>
  cases i with | mk m hm w _ _ _ ha' hb' hc' hw' =>
  have g := Path.mk (l.prod m) ((hl.union hm).subset (Layout.supp_prod ..))
    (fun z => f (v z.1) (w z.2)) _ _ _
    (ha.prod ha') (hb.prod hb') (hc.prod hc') (fun z => by linarith [hw z.1, hw' z.2])
  exact (trEq (Path u) (dev_ext (Layout.map_prod ..))
    (dev_ext (Layout.map_prod ..)) (dev_ext (Layout.map_prod ..))).mp g

lemma Path.price {x y z : Dev (Cp p)} (h : Path u x y z) (hu : u ∈ Set.Icc 0 1)
    {t} (P : Rate p t) :
    z.price P.P ≤ ↑(1-u) * x.price P.P + u * y.price P.P := by
  cases h with | mk _ hl _ _ _ _ ha hb _ hw =>
  exact P.P.sector_between hl ha hb hu _ _ _
    (fun i => by simpa only [Mid, Between, P.metric] using i.mid) (fun i _ => hw i)

end

variable [CommRing A] [Algebra (Cp p) A]

def Mix (u : ℝ) (x y z : Bell p A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a b c : ℕ+ → Dev A), (∀ᶠ t in divF, Path u (a t) (b t) (c t)) ∧
    mk p a ≤ x * cash ε ∧ mk p b ≤ y * cash ε ∧ z ≤ mk p c * cash ε

lemma Mix.of {a b c : ℕ+ → Dev A} (h : ∀ᶠ t in divF, Path u (a t) (b t) (c t)) :
    Mix u (mk p a) (mk p b) (mk p c) :=
  fun _ he => ⟨_,_,_,h,le_mul_of_one_le_right' (one_le_cash he.le),
    le_mul_of_one_le_right' (one_le_cash he.le), le_mul_of_one_le_right' (one_le_cash he.le)⟩

lemma Mix.refl (x : Bell p A) : Mix u x x x := by
  induction x using induction
  exact .of (Eventually.of_forall fun _ => .refl _)

variable {x y z r s t : Bell p A}

lemma Mix.mono (h : Mix u x y z) (hx : x ≤ r) (hy : y ≤ s) (hz : t ≤ z) :
    Mix u r s t := by
  intro ε he
  obtain ⟨_,_,_,g,i,j,k⟩ := h ε he
  exact ⟨_,_,_,g,i.trans (mul_le_mul_left hx _),j.trans (mul_le_mul_left hy _),hz.trans k⟩

lemma Mix.mul (h : Mix u x y z) (h' : Mix u r s t) : Mix u (x*r) (y*s) (z*t) := by
  intro ε he
  obtain ⟨a,b,c,g,i,j,k⟩ := h _ (half_pos he)
  obtain ⟨a',b',c',g',i',j',k'⟩ := h' _ (half_pos he)
  have eq (v w : Bell p A) : v * cash (ε/2) * (w * cash (ε/2)) = v * w * cash ε := by
    rw [mul_mul_mul_comm, ← cash_add, add_halves]
  refine ⟨fun t => (a t).times (a' t), fun t => (b t).times (b' t),
    fun t => (c t).times (c' t), ?_, (mul_le_mul' i i').trans (eq ..).le,
    (mul_le_mul' j j').trans (eq ..).le, (mul_le_mul' k k').trans (eq ..).le⟩
  exact (g.and g').mono fun _ v => v.1.joins v.2 _

lemma Mix.approx (h : ∀ ε : ℝ, 0 < ε →
    Mix u (x * cash ε) (y * cash ε) (z * cash (-ε))) : Mix u x y z := by
  intro ε he
  obtain ⟨a,b,c,g,i,j,k⟩ := h _ (half_pos he) _ (half_pos he)
  rw [mul_cash_le_iff, neg_neg] at k
  simp only [mul_assoc, ← cash_add, add_halves] at i j k
  exact ⟨a,b,c,g,i,j,k⟩

lemma Mix.prod {ι : Type*} {S : Finset ι} {x y z : ι → Bell p A}
    (h : ∀ i ∈ S, Mix u (x i) (y i) (z i)) :
    Mix u (∏ i ∈ S, x i) (∏ i ∈ S, y i) (∏ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Mix.refl (u := u) (1 : Bell p A))
  | insert _ _ hs ih =>
    rw [Finset.prod_insert hs, Finset.prod_insert hs, Finset.prod_insert hs]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma mix_cashes {a b c : ℕ+ → ℝ} (h : ∀ᶠ t in divF, c t ≤ (1-u)*a t + u*b t) :
    Mix u (cashes a : Bell p A) (cashes b) (cashes c) :=
  .of (h.mono fun _ k => (.plus (.refl _) k))

variable [CommRing B] [Algebra (Cp p) B]

lemma Mix.send (h : Mix u x y z) (f : A →ₐ[Cp p] B) :
    Mix u (send f x) (send f y) (send f z) := by
  intro ε he
  obtain ⟨a,b,c,g,i,j,k⟩ := h ε he
  refine ⟨fun t => (a t).maps f, fun t => (b t).maps f, fun t => (c t).maps f,
    g.mono fun _ v => v.maps _, ?_, ?_, ?_⟩

  · simpa [send_mk] using OrderHomClass.monotone (Bell.send f) i
  · simpa [send_mk] using OrderHomClass.monotone (Bell.send f) j
  · simpa [send_mk] using OrderHomClass.monotone (Bell.send f) k

/-! ### Channels: arbitrary scored changes of coefficients -/

abbrev Dev.via (g : Dev (A →ₗ[Cp p] B)) (x : Dev A) : Dev B := g.joins x (fun l v => l v)

lemma bill_via {t} (P : Rate p t) (r : Listen p B) (g : Dev (A →ₗ[Cp p] B)) (x : Dev A) :
    P.bill r (g.via x) = P.bill (r.joins g fun a b => a.comp b) x :=
  Device.price_eq _ (Equiv.prodAssoc ..).symm (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    (fun _ => rfl) (fun _ => (add_assoc ..).symm)

lemma Cmp.via {x y : ℕ+ → Dev A} (h : Cmp p x y) (g : ℕ+ → Dev (A →ₗ[Cp p] B)) :
    Cmp p (fun t => (g t).via (x t)) (fun t => (g t).via (y t)) :=
  fun ε he => (h ε he).mono fun _ k _ _ => by rw [bill_via,bill_via]; exact k _ _

def via (g : ℕ+ → Dev (A →ₗ[Cp p] B)) : Bell p A →o Bell p B where
  toFun := Quotient.map (fun x t => (g t).via (x t))
    (fun _ _ h => ⟨h.1.via g,h.2.via g⟩)
  monotone' := by
    intro x y
    induction x using induction
    induction y using induction
    exact fun h => Cmp.via h _

lemma via_mk (g : ℕ+ → Dev (A →ₗ[Cp p] B)) (x) :
    via g (mk p x) = mk p fun t => (g t).via (x t) := rfl

lemma via_mul_cashes (g : ℕ+ → Dev (A →ₗ[Cp p] B)) (x : Bell p A) (a) :
    via g (x * cashes a) = via g x * cashes a := by
  induction x using induction
  rw [mk_mul_cashes,via_mk,via_mk,mk_mul_cashes]
  exact eq_of_device (Eventually.of_forall fun _ _ =>
    Device.same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => (add_assoc ..).symm))

lemma via_mul_cash (g : ℕ+ → Dev (A →ₗ[Cp p] B)) (x : Bell p A) (a) :
    via g (x * cash a) = via g x * cash a := via_mul_cashes ..

lemma Mix.via (h : Mix u x y z) {a b c : ℕ+ → Dev (A →ₗ[Cp p] B)}
    (i : ∀ᶠ t in divF, Path u (a t) (b t) (c t)) :
    Mix u (via a x) (via b y) (via c z) := by
  intro ε he
  obtain ⟨r,s,t,f,k,l,m⟩ := h ε he
  refine ⟨fun j => (a j).via (r j), fun j => (b j).via (s j), fun j => (c j).via (t j),
    (i.and f).mono (fun _ v => v.1.joins v.2 _), ?_, ?_, ?_⟩
  · simpa [via_mul_cash,via_mk] using (Bell.via a).monotone k
  · simpa [via_mul_cash,via_mk] using (Bell.via b).monotone l
  · simpa [via_mul_cash,via_mk] using (Bell.via c).monotone m

lemma move_via (f : Site ≃ Site) (hf : ∀ s t, rho (f s) (f t) = rho s t)
    (g : ℕ+ → Dev (A →ₗ[Cp p] B)) (x : Bell p A) :
    move f hf (via g x) = via (fun t => (g t).move f) (move f hf x) := by
  induction x using induction
  rw [via_mk,move_mk,move_mk,via_mk]
  exact congrArg _ (funext fun _ => Dev.move_joins ..)

abbrev slideEquiv (d : Base) : Site ≃ Site where
  toFun := shift d
  invFun := shift (-d)
  left_inv x := by simp [shift_shift]
  right_inv x := by simp [shift_shift]

abbrev slide (d : Base) : Bell p A →*o Bell p A := move (slideEquiv d) (rho_shift d)

lemma slide_slide (a b : Base) (x : Bell p A) :
    slide b (slide a x) = slide (a+b) x :=
  move_move _ _ _ _ _ _ (shift_shift a b) x

@[simp] lemma slide_zero (x : Bell p A) : slide 0 x = x := move_id _ _ zero_shift x

end OAI.NumberTheory.BSD.C02.Bell
