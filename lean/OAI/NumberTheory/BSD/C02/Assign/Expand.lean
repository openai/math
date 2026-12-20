module

public import OAI.NumberTheory.BSD.C02.Assign.Stamp
public import OAI.NumberTheory.BSD.C02.Fixed.Trays
public import OAI.NumberTheory.BSD.C02.Backup.Pad

/-!
# Expansion along plans

A raw point at a stamp expands canonically to any larger stamp (one it can
tile), provided the point respects internal symmetries. We verify this
and the compatibility of operations with expansion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.RowWeb

/-! ## Placing stacks -/

variable {Site : Type} {C : Catalog Site} {I : Type*}
    (W : RowWeb I C) [W.TrayData] [W.Trays]
    {R S : Rack C} {A B D E : Row I}

open scoped Coh
open Trays

/-- A stack with row placement. -/
def place (K : Slot) (p : Row.Iso (K.row*A) B) (x : K → W R A) : W R B :=
  W.reindex p (W.stack K x)

omit [W.Trays] in
theorem reindex_place (K : Slot) (p : Row.Iso (K.row*A) B) (x : K → W R A) (q : B.Iso D) :
    W.reindex q (W.place K p x) = W.place K (p.trans q) x :=
  W.move_move ..

theorem move_place (K : Slot) (p : Row.Iso (K.row*A) B) (x : K → W R A)
    (e : R.Iso S) (q : B.Iso D) :
    W.move e q (W.place K p x) =
      W.place K (p.trans q) (fun k => W.move e (.refl A) (x k)) := by
  unfold place
  rw [← move_stack_prod]
  web_diagram

theorem place_congr {K L : Slot} {p : Row.Iso (K.row*A) B} {q : Row.Iso (L.row*D) B}
    {x : K → W R A} {y : L → W R D} (f : K ≃ L) (a : K → A.Iso D)
    (hp : p = (Row.copyIso K L f a).trans q)
    (hx : ∀ k, W.reindex (a k) (x k) = y (f k)) :
    W.place K p x = W.place L q y := by
  unfold place reindex at *
  rw [hp, show Rack.Iso.refl R = (Rack.Iso.refl R).trans (.refl R) from rfl,
    move_trans, move_stack]
  simp only [hx, Equiv.apply_symm_apply, Rack.Iso.trans_refl]

theorem place_one (x : W R A) (q : A.Iso B) :
    W.place 1 ((Row.unitProd A).trans q) (fun _ => x) = W.reindex q x := by
  unfold place
  rw [stack_const]
  conv_rhs => rw [← W.unit_ltensor x]
  web_diagram

theorem place_place (K L : Slot) (p : Row.Iso (K.row*A) B) (q : Row.Iso (L.row*D) A)
    (x : K → L → W R D) :
    W.place K p (fun k => W.place L q (x k)) =
      W.place (K*L) ((Row.prodAssoc _ _ _).trans ((Row.Iso.prod (.refl _) q).trans p))
        (fun z => x z.1 z.2) := by
  unfold place reindex
  rw [← move_stack_prod, ← fuse_stack]
  web_diagram

theorem place_ten (K : Slot) (p : Row.Iso (K.row*A) B)
    (x : K → W R A) (y : W S D) :
    W.ten (W.place K p x) y =
      W.place K ((Row.prodAssoc _ _ _).symm.trans (p.prod (.refl _))) (fun k => W.ten (x k) y) := by
  unfold place
  rw [← stack_ten]
  web_diagram

theorem ten_place (K : Slot) (p : Row.Iso (K.row*A) B)
    (x : W R D) (y : K → W S A) :
    W.ten x (W.place K p y) =
      W.place K ((Row.prodExch _ _ _).trans (.prod (.refl _) p)) (fun k => W.ten x (y k)) := by
  rw [← move_swap, place_ten]
  unfold place
  have : (fun k => W.ten x (y k)) = (fun k => W.move (.swap S R) (Row.prodComm _ _)
      (W.ten (y k) x)) := funext fun k => (W.move_swap ..).symm
  rw [this, ← move_stack_prod]
  web_diagram

theorem place_ltensor (K : Slot) (p : Row.Iso (K.row*A) B)
    (x : K → W 1 A) (y : W S D) :
    W.ltensor (W.place K p x) y =
      W.place K ((Row.prodAssoc _ _ _).symm.trans (p.prod (.refl _)))
        (fun k => W.ltensor (x k) y) := by
  unfold ltensor
  rw [place_ten, move_place]; rfl

theorem ltensor_place (K : Slot) (p : Row.Iso (K.row*A) B)
    (x : W 1 D) (y : K → W S A) :
    W.ltensor x (W.place K p y) =
      W.place K ((Row.prodExch _ _ _).trans (.prod (.refl _) p))
        (fun k => W.ltensor x (y k)) := by
  unfold ltensor
  rw [ten_place, move_place]; rfl

abbrev arrayPlace (K L : Slot) (p : Row.Iso (K.row*A) B) :
    Row.Iso (K.row*(L.row*A)) (L.row*B) :=
  (Row.prodExch _ _ _).trans (.prod (.refl _) p)

theorem place_stack (K L : Slot) (p : Row.Iso (K.row*A) B)
    (x : K → L → W R A) :
    W.place K (arrayPlace K L p) (fun k => W.stack L (x k)) =
      W.stack L (fun l => W.place K p (fun k => x k l)) := by
  unfold place reindex
  rw [← move_stack_prod, ← W.stack_stack K L x]
  web_diagram

theorem place_mix (K L : Slot) (p : Row.Iso (K.row*A) B)
    (g : L.GLQ) (x : K → W R (L.row*A)) :
    W.place K (arrayPlace K L p) (fun k => W.mix L g (x k)) =
      W.mix L g (W.place K (arrayPlace K L p) x) := by
  have h (y : K → W R (L.row*A)) :
      W.place K (arrayPlace K L p) y = W.move (.refl _) (.prod (.refl _) p)
        (W.reindex (Row.prodExch _ _ _) (W.stack K y)) := by
    unfold place
    web_diagram
  rw [h, h, mix_move, mix_stack]

end OAI.NumberTheory.BSD.C02.RowWeb

namespace OAI.NumberTheory.BSD.C02.Assign.Stamp
open HeckeWeil AR G RowWeb Trays
open scoped RowWeb.Coh

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ}
  {W : RowWeb I C} {s t u : Stamp L A}

/-- Rename by a link. -/
abbrev Link.on (p : s.Link t) : s.Raw W → t.Raw W :=
  W.move p.e.map p.iso

/-- Symmetry condition on a raw point. -/
def Good (s : Stamp L A) (x : s.Raw W) : Prop :=
  ∀ p : s.Link s, p.on x = x

namespace Good

variable {x y : s.Raw W}

theorem zero (s : Stamp L A) : s.Good (W := W) 0 :=
  fun p => W.move_zero p.e.map p.iso

theorem inf (h : s.Good x) (g : s.Good y) : s.Good (x ⊓ y) :=
  fun p => (W.move_inf ..).trans <| congrArg₂ _ (h p) (g p)

theorem sup (h : s.Good x) (g : s.Good y) : s.Good (x ⊔ y) :=
  fun p => (W.move_sup ..).trans <| congrArg₂ _ (h p) (g p)

theorem shift (h : s.Good x) (r) : s.Good (shift x r) :=
  fun p => (W.move_shift ..).trans <| congrArg (AR.shift · r) (h p)

theorem gate (h : s.Good x) (g : A ⟶ᵍ B) : (s.gate g).Good x :=
  fun p => h (p.ungate g)

theorem prod {t : Stamp L B} {y : t.Raw W} (h : s.Good x) (g : t.Good y) :
    (s.prod t).Good (W.ten x y) := by
  intro r
  obtain ⟨p,q,rfl⟩ := Link.auto_prod r
  exact (W.move_prod p.e.map q.e.map p.iso q.iso x y).trans (congrArg₂ W.ten (h p) (g q))

variable [W.TrayData] [W.Trays]

theorem stack (K : Slot) {x : K → s.Raw W} (h : ∀ k, s.Good (x k)) :
    (s.array K).Good (W.stack K x) := by
  intro r
  obtain ⟨p,rfl⟩ := Link.auto_array K r
  exact (W.move_stack_prod K p.e.map p.iso x).trans (congrArg _ (funext fun k => h k p))

theorem mix (K : Slot) (g : K.GLQ) {x : (s.array K).Raw W} (h : (s.array K).Good x) :
    (s.array K).Good (W.mix K g x) := by
  intro r
  obtain ⟨p,rfl⟩ := Link.auto_array K r
  exact (mix_move K g p.e.map p.iso x).symm.trans (congrArg _ (h (p.array K)))

end Good

variable [W.TrayData] [W.Trays]

namespace Plan

/-- Expand a raw point by stacking its named images according to the plan. -/
def expand (p : s.Plan t) (x : s.Raw W) : t.Raw W :=
  W.place p.K p.iso (fun k => W.move (p.e k).map (.refl _) x)

theorem expand_zero (p : s.Plan t) : p.expand (W := W) 0 = 0 := by
  simp only [expand, place, reindex, move_zero, stack_zero]

theorem expand_inf (p : s.Plan t) (x y : s.Raw W) :
    p.expand (x ⊓ y) = p.expand x ⊓ p.expand y := by
  simp only [expand, place, reindex, move_inf, stack_inf]

theorem expand_sup (p : s.Plan t) (x y : s.Raw W) :
    p.expand (x ⊔ y) = p.expand x ⊔ p.expand y := by
  simp only [expand, place, reindex, move_sup, stack_sup]

theorem expand_shift (p : s.Plan t) (x : s.Raw W) (r) :
    p.expand (shift x r) = shift (p.expand x) r := by
  simp only [expand, place, reindex, move_shift, stack_shift]

theorem dist_expand (p : s.Plan t) (x y : s.Raw W) :
    dist (p.expand x) (p.expand y) = dist x y := by
  unfold expand place reindex
  rw [dist_move]
  exact W.dist_stack_of_const p.K (fun _ => W.dist_move ..)

theorem len_expand (p : s.Plan t) (x : s.Raw W) :
    len (p.expand x) = len x := by
  rw [W.len_affine _ p.dist_expand p.expand_shift, p.expand_zero, len_zero, add_zero]

theorem single_expand (p : s.Link t) (x : s.Raw W) :
    (single p).expand x = p.on x := by
  refine (W.place_one (W.move p.e.map (.refl _) x) p.iso).trans ?_
  unfold Link.on
  web_diagram

theorem refl_expand (x : s.Raw W) :
    (single (.refl s)).expand x = x :=
  (single_expand ..).trans (W.move_refl _)

theorem trans_expand (p : s.Plan t) (q : t.Plan u) (x : s.Raw W) :
    (p.trans q).expand x = q.expand (p.expand x) := by
  unfold expand
  simp only [move_place, move_move]
  rw [place_place]
  rfl

theorem independent (p q : s.Plan t) {x : s.Raw W} (h : s.Good x) :
    p.expand x = q.expand x := by
  obtain ⟨f,a,ha,hp⟩ := match_plans p q
  apply W.place_congr f (fun k => (a k).iso) hp
  intro k
  conv_rhs => rw [← h (a k)]
  rw [ha]
  unfold Link.on
  web_diagram

theorem good (p : s.Plan t) {x : s.Raw W} (h : s.Good x) : t.Good (p.expand x) := by
  intro r
  rw [← single_expand, ← trans_expand]
  exact independent _ _ h

theorem prod_expand {s' t' : Stamp L B} (p : s.Plan t) (q : s'.Plan t')
    (x : s.Raw W) (y : s'.Raw W) :
    (p.prod q).expand (W.ten x y) = W.ten (p.expand x) (q.expand y) := by
  unfold expand
  rw [place_ten]
  simp only [ten_place]
  rw [place_place]
  -- Slot and placement defeq. Check legs transported within each slot.
  refine congrArg (W.place (p.K * q.K) (p.prod q).iso) ?_
  funext k
  exact W.move_prod (p.e k.1).map (q.e k.2).map (.refl _) (.refl _) x y

theorem expand_stack (p : s.Plan t) (K : Slot) (x : K → s.Raw W) :
    (p.array K).expand (W.stack K x) = W.stack K (fun k => p.expand (x k)) := by
  symm
  refine (W.place_stack p.K K p.iso (fun j k =>
    W.move (p.e j).map (.refl _) (x k))).symm.trans ?_
  refine congrArg (W.place p.K (arrayPlace p.K K p.iso)) ?_
  exact funext fun j => (W.move_stack_prod K (p.e j).map (.refl _) _).symm

theorem expand_mix (p : s.Plan t) (K : Slot) (g : K.GLQ) (x : (s.array K).Raw W) :
    (p.array K).expand (W.mix K g x) = W.mix K g ((p.array K).expand x) := by
  symm
  refine (W.place_mix p.K K p.iso g (fun j =>
    W.move (p.e j).map (.refl _) x)).symm.trans ?_
  refine congrArg (W.place p.K (arrayPlace p.K K p.iso)) ?_
  exact funext fun j => mix_move K g (p.e j).map (.refl _) x

end Plan
end OAI.NumberTheory.BSD.C02.Assign.Stamp

namespace OAI.NumberTheory.BSD.C02.RowWeb
open Assign.Stamp
open scoped Coh

variable {Site : Type} {C : Catalog Site} {I : Type} {R S : Rack C}
  {A B D E : Row I} (W : RowWeb I C)

theorem ten_ltensor_pair (x : W 1 A) (y : W R D) (z : W 1 B) (w : W S E) :
    W.ten (W.ltensor x y) (W.ltensor z w) =
      W.reindex (cross A B D E) (W.ltensor (W.ltensor x z) (W.ten y w)) := by
  unfold ltensor
  conv_lhs =>
    rw [move_ten, ten_move, ten_assoc_move, ← W.move_assoc y z w, ← W.move_swap z y]
  web_diagram

variable [W.TrayData] [W.Trays]
open Trays

theorem placed_stack_ltensor (K : Slot) (x : K → W 1 A) (y : W R D) :
    W.reindex (Row.prodAssoc _ _ _) (W.ltensor (W.stack K x) y) =
      W.stack K (fun k => W.ltensor (x k) y) := by
  unfold ltensor
  rw [← move_stack_prod, ← stack_ten]
  web_diagram

theorem placed_mix_ltensor (K : Slot) (g : K.GLQ) (x : W 1 (K.row*A)) (y : W R D) :
    W.mix K g (W.reindex (Row.prodAssoc _ _ _) (W.ltensor x y)) =
      W.reindex (Row.prodAssoc _ _ _) (W.ltensor (W.mix K g x) y) := by
  have h (z : W 1 (K.row*A)) :
      W.reindex (Row.prodAssoc _ _ _) (W.ltensor z y) =
      W.move (.leftUnit R) (.prod (.refl _) (.refl _))
        (W.reindex (Row.prodAssoc _ _ _) (W.ten z y)) := by web_diagram
  rw [h, h, mix_move, mix_ten]

theorem place_zero (K : Slot) (p : Row.Iso (K.row*A) B) :
    W.place K p (fun _ => W.o R A) = 0 := by
  unfold place reindex o
  rw [stack_zero, move_zero]

end OAI.NumberTheory.BSD.C02.RowWeb

namespace OAI.NumberTheory.BSD.C02.Assign.Stamp

/-! ## Incorporating the spectator origins -/

open HeckeWeil AR G RowWeb Trays
open scoped RowWeb.Coh

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ} {W : RowWeb I C} (P : Profile L W)
  {s t : Stamp L A}

def form (s : Stamp L A) (x : W 1 s.bill) : s.Raw W :=
  W.reindex s.pack (W.ltensor x (P.y s.n))

theorem form_shift (x : W 1 s.bill) (r) :
    s.form P (shift x r) = shift (s.form P x) r := by
  unfold form reindex
  rw [shift_ltensor, move_shift]

theorem form_prod {t : Stamp L B} (x : W 1 s.bill) (y : W 1 t.bill) :
    (s.prod t).form P (W.ltensor x y) = W.ten (s.form P x) (t.form P y) := by
  unfold form reindex
  rw [move_ten, ten_move, ten_ltensor_pair, ← P.mul]
  -- just compose the reindexings
  unfold reindex
  rw [move_move, move_move]
  rw [show (Rack.Iso.refl s.n.rack).prod (.refl t.n.rack) = .refl _ from
    Rack.Iso.ext (by rintro (_|_) <;> rfl)]
  rfl

variable [W.TrayData] [W.Trays]

theorem Plan.expand_form (p : s.Plan t) (x : W 1 s.bill) :
    p.expand (s.form P x) =
      t.form P (W.place p.K p.out (fun _ => x)) := by
  unfold expand form
  rw [place_ltensor, reindex_place]
  let e (k : p.K) : Row.Iso (s.bill*s.n.slot.row) (s.bill*t.n.slot.row) :=
    .prod (.refl _) (fun _ => (p.e k).perm)
  refine W.place_congr (.refl _) (fun k => s.pack.symm.trans (e k)) ?_ ?_
  · funext i
    apply Equiv.ext
    rintro ⟨k,w⟩
    obtain ⟨⟨d,y⟩,rfl⟩ := (s.pack i).surjective w
    let f (z : s.bill i × _) :=
      t.pack i (p.out i (k,z.1), (p.e k).perm z.2)
    change p.iso i (k, s.pack i (d,y)) = f ((s.pack i).symm (s.pack i (d,y)))
    rw [Equiv.symm_apply_apply]
    exact p.pack i k d y
  · intro k
    unfold reindex
    rw [move_move, move_move]
    have eq : s.pack.trans (s.pack.symm.trans (e k)) = e k := by
      funext i; exact Equiv.ext fun _ => congrArg (e k i) ((s.pack i).symm_apply_apply _)
    change W.move (p.e k).map (s.pack.trans (s.pack.symm.trans (e k))) _ = _
    rw [eq]
    unfold e
    rw [move_ltensor]
    exact congrArg₂ W.ltensor (W.move_refl x) (P.rename (p.e k))

theorem Plan.expand_origin (p : s.Plan t) : p.expand (s.form P 0) = t.form P 0 := by
  rw [p.expand_form, W.place_zero]

theorem good_origin (s : Stamp L A) : s.Good (s.form P 0) := by
  intro p
  rw [← Plan.single_expand, Plan.expand_origin]

omit [W.TrayData] [W.Trays] in
private theorem form_array (K : Slot) (x : W 1 (K.row * s.bill)) :
    (s.array K).form P x =
      W.move (.refl _) (.prod (.refl _) s.pack)
        (W.reindex (Row.prodAssoc _ _ _) (W.ltensor x (P.y s.n))) := by
  unfold form reindex
  rw [move_move]; rfl

theorem form_stack (K : Slot) (x : K → W 1 s.bill) :
    (s.array K).form P (W.stack K x) = W.stack K (fun k => s.form P (x k)) := by
  rw [form_array, placed_stack_ltensor, move_stack_prod]
  rfl

theorem form_mix (K : Slot) (g : K.GLQ) (x : W 1 (K.row * s.bill)) :
    (s.array K).form P (W.mix K g x) = W.mix K g ((s.array K).form P x) := by
  rw [form_array, form_array, mix_move, placed_mix_ltensor]

end OAI.NumberTheory.BSD.C02.Assign.Stamp
