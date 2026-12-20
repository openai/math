module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.RawSheet
public import OAI.NumberTheory.BSD.RADCOM.Cat.Arr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Plus

/-!
# Raw sheet dictionary

`obj`, `single`, `cut`, `arrow` go from raw types into sheet.
`lab`, `eval`, `piece`, `hom` translate back.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

open Sheet

/-- View an object as a sheet object. -/
def obj (A : O) : r.sheet.Ob := A

/-- View a sheet object as an object label. -/
def lab (X : r.sheet.Ob) : O := X

@[simp] theorem lab_obj (A) : r.lab (r.obj A) = A := rfl
@[simp] theorem obj_lab (X) : r.obj (r.lab X) = X := rfl

theorem obj_injective : Function.Injective r.obj := fun _ _ h => h
theorem obj_surjective : Function.Surjective r.obj := fun X => ⟨r.lab X, rfl⟩

@[simp] theorem obj_inj (A B) : r.obj A = r.obj B ↔ A = B := .rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (A B) : r.obj (r.plus A B) = r.obj A ⊞ r.obj B := rfl

def single (A) : E A →+ r.sheet.El := r.inj A

def eval (A) : r.sheet.El →+ E A := r.atObj A

@[simp] theorem eval_single (A x) : r.eval A (r.single A x) = x := r.atObj_inj A x

theorem eval_single_ne (h : A ≠ B) (x) : r.eval A (r.single B x) = 0 := r.atObj_inj_ne h x

theorem single_injective (A) : Function.Injective (r.single A) := r.inj_injective A

@[simp] theorem single_inj (A x y) : r.single A x = r.single A y ↔ x = y :=
  (r.single_injective A).eq_iff

@[simp] theorem single_mem (A x) : r.single A x ∈ (r.obj A).full := r.inj_mem A x

theorem single_eval (A x) : r.single A (r.eval A x) = (r.obj A).id x := rfl

theorem single_eval_of_mem {x} (hx : x ∈ (r.obj A).full) :
    r.single A (r.eval A x) = x := Ob.id_apply hx

theorem mem_full (A x) : x ∈ (r.obj A).full ↔ ∃ y, r.single A y = x :=
  ⟨fun h => ⟨_, r.single_eval_of_mem h⟩, by rintro ⟨y,rfl⟩; exact r.single_mem A y⟩

theorem eval_ext {x y} (h : ∀ A, r.eval A x = r.eval A y) : x = y := r.amb_ext h

theorem obj_zip (A B x y) :
    (r.obj A).zip (r.obj B) x y = r.single _ (r.pair A B (r.eval A x, r.eval B y)) :=
  r.block_pair A B x y

theorem single_pair (A B x y) : r.single _ (r.pair A B (x, y)) =
    (r.obj A).zip (r.obj B) (r.single A x) (r.single B y) := by
  simp [obj_zip]

def cut (U : AddSubgroup (E A)) (h : r.good U) : r.sheet.Cut :=
  ⟨r.embed U, r.adm_embed h⟩

def piece (A) (U : r.sheet.Cut) : AddSubgroup (E A) := r.down A U.sg

section Cuts
variable (U V : AddSubgroup (E A))

theorem mem_cut (h : r.good U) (x) :
    x ∈ r.cut U h ↔ ∃ y ∈ U, r.single A y = x := .rfl

@[simp] theorem single_mem_cut (h : r.good U) (x) :
    r.single A x ∈ r.cut U h ↔ x ∈ U := r.inj_mem_embed U x

theorem cut_le {U : AddSubgroup (E A)} (h : r.good U) :
    r.cut U h ≤ (r.obj A).full := AddSubgroup.map_mono le_top

@[simp] theorem cut_top (A) : r.cut _ (r.good_top A) = (r.obj A).full := rfl

@[simp] theorem cut_bot (A) : r.cut _ (r.good_bot A) = ⊥ :=
  Cut.sg_injective (AddSubgroup.map_bot (r.single A))

theorem cut_inf (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_inf hu hv) = r.cut U hu ⊓ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_inf U V _ (r.single_injective A))

theorem cut_sup (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_sup hu hv) = r.cut U hu ⊔ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_sup U V (r.single A))

theorem cut_congr {U V : AddSubgroup (E A)} {hu : r.good U} {hv : r.good V}
    (e : U = V) : r.cut U hu = r.cut V hv := by subst e; rfl

theorem piece_good (A S) : r.good (r.piece A S) :=
  (show r.Adm S.sg from S.adm).down_good A

theorem mem_piece (A S x) : x ∈ r.piece A S ↔ r.single A x ∈ S :=
  (show r.Adm S.sg from S.adm).mem_down A x

theorem eval_mem_piece (A) {S x} (hx : x ∈ S) : r.eval A x ∈ r.piece A S := ⟨x,hx,rfl⟩

theorem piece_mono (A) : Monotone (r.piece A) := fun _ _ h => AddSubgroup.map_mono h

@[simp] theorem piece_bot (A) : r.piece A ⊥ = ⊥ := AddSubgroup.map_bot (r.eval A)

theorem piece_inf (A S T) : r.piece A (S ⊓ T) = r.piece A S ⊓ r.piece A T :=
  (show r.Adm S.sg from S.adm).down_inf T.adm A

theorem piece_sup (A S T) : r.piece A (S ⊔ T) = r.piece A S ⊔ r.piece A T :=
  AddSubgroup.map_sup S.sg T.sg (r.eval A)

@[simp] theorem piece_cut (h : r.good U) : r.piece A (r.cut U h) = U := r.down_embed U

theorem piece_cut_ne (e : B ≠ A) (h : r.good U) :
    r.piece B (r.cut U h) = ⊥ := r.down_embed_ne e U

@[simp] theorem piece_full (A) : r.piece A (r.obj A).full = ⊤ :=
  r.piece_cut _ (r.good_top A)

theorem cut_le_iff (h : r.good U) (S) : r.cut U h ≤ S ↔ U ≤ r.piece A S := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa using r.piece_mono A e
  · rintro _ ⟨x,hx,rfl⟩
    exact (r.mem_piece A S x).mp (e hx)

@[simp] theorem cut_le_cut (hu : r.good U) (hv : r.good V) :
    r.cut U hu ≤ r.cut V hv ↔ U ≤ V := by rw [cut_le_iff, piece_cut]

@[simp] theorem cut_inj (hu : r.good U) (hv : r.good V) :
    r.cut U hu = r.cut V hv ↔ U = V := by simp [le_antisymm_iff]

theorem cut_piece (A S) :
    r.cut _ (r.piece_good A S) = S ⊓ (r.obj A).full := by
  refine le_antisymm (le_inf ((r.cut_le_iff ..).mpr le_rfl) (r.cut_le _)) ?_
  rintro x ⟨hx,xa⟩
  exact ⟨_, r.eval_mem_piece A hx, r.single_eval_of_mem xa⟩

theorem cut_piece_of_le {S} (h : S ≤ (r.obj A).full) :
    r.cut _ (r.piece_good A S) = S := (r.cut_piece A S).trans (inf_eq_left.mpr h)

theorem exists_cut {S} (h : S ≤ (r.obj A).full) :
    ∃ (U : AddSubgroup (E A)) (hu : r.good U), r.cut U hu = S :=
  ⟨_, _, r.cut_piece_of_le h⟩

end Cuts

def arrow (f : E A →+ E B) (h : r.Admits f) : r.sheet.Arr :=
  ⟨r.obj A, r.obj B, r.block f, ⟨f,h,rfl⟩⟩

abbrev wireArr (f : E A →+ E B) (h : f ∈ r.wire A B) : r.sheet.Arr :=
  r.arrow f (r.admits_wire h)

/-- Matrix entry of an arrow. -/
def hom (A B) (f : r.sheet.Arr) : E A →+ E B := r.entry A B f.run

section Arrows
variable (f : E A →+ E B) (hf : r.Admits f)

@[simp] theorem src_arrow : (r.arrow f hf).src = r.obj A := rfl
@[simp] theorem tgt_arrow : (r.arrow f hf).tgt = r.obj B := rfl
theorem arrow_on : r.arrow f hf :ₒ r.obj A ⟶ r.obj B := ⟨rfl,rfl⟩

theorem arrow_apply (x) : r.arrow f hf x = r.single B (f (r.eval A x)) := rfl

@[simp] theorem arrow_single (x) :
    r.arrow f hf (r.single A x) = r.single B (f x) := by simp [arrow_apply]

theorem arrow_congr {f g : E A →+ E B} {hf : r.Admits f} {hg : r.Admits g}
    (e : f = g) : r.arrow f hf = r.arrow g hg := by subst e; rfl

@[simp] theorem arrow_id (A) :
    r.arrow _ (r.admits_id A) = (r.obj A).id := rfl

@[simp] theorem arrow_zero (A B) :
    r.arrow _ (r.admits_zero A B) = (r.obj A).zero (r.obj B) :=
  Arr.ext rfl rfl fun _ => map_zero (r.single B)

theorem arrow_add (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow _ (hf.add hg) = r.arrow f hf + r.arrow g hg := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.add_apply ((r.arrow_on f hf).par (r.arrow_on g hg))]
  simp [arrow_apply]

theorem arrow_neg : r.arrow _ hf.neg = -r.arrow f hf := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

theorem arrow_comp (g : E C →+ E A) (hg : r.Admits g) :
    r.arrow _ (hf.comp hg) = r.arrow f hf ⊚ r.arrow g hg := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [arrow_apply]

@[simp] theorem arrow_fst (A B) :
    r.arrow _ (r.admits_wire (r.fst_wire A B)) = (r.obj A).fst (r.obj B) := rfl

@[simp] theorem arrow_snd (A B) :
    r.arrow _ (r.admits_wire (r.snd_wire A B)) = (r.obj A).snd (r.obj B) := rfl

@[simp] theorem arrow_inl (A B) :
    r.arrow _ (r.admits_wire (r.inl_wire A B)) = (r.obj A).inl (r.obj B) := rfl

@[simp] theorem arrow_inr (A B) :
    r.arrow _ (r.admits_wire (r.inr_wire A B)) = (r.obj A).inr (r.obj B) := rfl

theorem hom_apply (A B a x) : r.hom A B a x = r.eval B (a (r.single A x)) := rfl

@[simp] theorem hom_arrow : r.hom A B (r.arrow f hf) = f := r.entry_block f

@[simp] theorem arrow_inj (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow f hf = r.arrow g hg ↔ f = g :=
  ⟨fun e => by simpa using congrArg (r.hom A B) e, fun e => r.arrow_congr e⟩

theorem exists_arrow {a} (ha : a :ₒ r.obj A ⟶ r.obj B) :
    ∃ (f : E A →+ E B) (hf : r.Admits f), r.arrow f hf = a := by
  have h : a.run ∈ r.sheet.arrows (r.obj A) (r.obj B) := by
    rw [← ha.src, ← ha.tgt]
    exact a.good
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf, Arr.ext ha.src.symm ha.tgt.symm (DFunLike.congr_fun e)⟩

theorem admits_hom (A B a) : r.Admits (r.hom A B a) := by
  obtain ⟨f,hf,e⟩ := r.exists_arrow
    (a := (r.obj B).id ⊚ a ⊚ (r.obj A).id) (A := A) (B := B) ⟨rfl,rfl⟩
  suffices r.hom A B a = f from this ▸ hf
  ext x
  apply r.single_injective
  rw [← r.arrow_single f hf, e, Arr.comp_apply, Arr.comp_apply, Ob.id_apply (r.single_mem ..)]
  rfl

theorem arrow_hom_of_on {a} (ha : a :ₒ r.obj A ⟶ r.obj B) :
    r.arrow _ (r.admits_hom A B a) = a := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  exact r.arrow_congr (r.hom_arrow f hf)

theorem arrow_hom (A B a) :
    r.arrow _ (r.admits_hom A B a) = (r.obj B).id ⊚ a ⊚ (r.obj A).id :=
  Arr.ext rfl rfl fun _ => rfl

theorem map_arrow (S) :
    (r.arrow f hf).map S = r.cut _ (hf.map (r.piece_good A S)) :=
  Cut.sg_injective (r.map_block S.sg f)

theorem comap_arrow (T) :
    (r.arrow f hf).comap T = r.cut _ (hf.comap (r.piece_good B T)) :=
  Cut.sg_injective (r.comap_block T.adm f)

theorem cut_map (U) (hu : r.good U) :
    r.cut _ (hf.map hu) = (r.arrow f hf).map (r.cut U hu) := by
  rw [map_arrow]
  exact r.cut_congr (by simp)

theorem cut_comap (V) (hv : r.good V) :
    r.cut _ (hf.comap hv) = (r.arrow f hf).comap (r.cut V hv) := by
  rw [comap_arrow]
  exact r.cut_congr (by simp)

theorem piece_map {a} (ha : a :ₒ r.obj A ⟶ r.obj B) (S) :
    r.piece B (a.map S) = (r.piece A S).map (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [map_arrow, piece_cut, hom_arrow]

theorem piece_comap {a} (ha : a :ₒ r.obj A ⟶ r.obj B) (T) :
    r.piece A (a.comap T) = (r.piece B T).comap (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [comap_arrow, piece_cut, hom_arrow]

theorem ker_arrow :
    (r.arrow f hf).ker = r.cut _ (hf.comap (r.good_bot B)) := by
  rw [r.cut_comap f hf _ (r.good_bot B), cut_bot]; rfl

theorem im_arrow :
    (r.arrow f hf).im = r.cut _ (hf.map (r.good_top A)) :=
  (r.cut_map f hf _ (r.good_top A)).symm

theorem mono_arrow : (r.arrow f hf).Mono ↔ Function.Injective f := by
  rw [Arr.Mono, ker_arrow, ← r.cut_bot A, cut_inj, ← le_bot_iff, injective_iff_map_eq_zero]
  exact ⟨fun h x hx => h (show x ∈ _ from hx), fun h x hx => h x hx⟩

theorem epi_arrow : (r.arrow f hf).Epi ↔ Function.Surjective f := by
  rw [Arr.Epi, im_arrow, tgt_arrow, ← cut_top, cut_inj]
  refine ⟨fun h y => ?_, AddSubgroup.map_top_of_surjective f⟩
  have hy : y ∈ (⊤ : AddSubgroup (E A)).map f := by rw [h]; trivial
  obtain ⟨x,_,e⟩ := hy
  exact ⟨x,e⟩

theorem Admits.both {r : Raw O E} {f : E A →+ E B} (hf : r.Admits f) {g : E A →+ E C} (hg : r.Admits g) :
    r.Admits (r.both f g) := by
  have e : r.both f g = (r.inl B C).comp f + (r.inr B C).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [e]
  exact ((r.admits_wire (r.inl_wire ..)).comp hf).add ((r.admits_wire (r.inr_wire ..)).comp hg)

theorem arrow_both (g : E A →+ E C) (hg : r.Admits g) :
    r.arrow _ (hf.both hg) = (r.arrow f hf).pair (r.arrow g hg) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [(r.arrow_on f hf).pair_apply (r.arrow_on g hg)]
  simp [arrow_apply, both_apply, obj_zip]

theorem cut_graph :
    r.cut (r.graph f) hf = (r.arrow f hf).graph := by
  rw [Arr.graph, src_arrow, ← arrow_id, ← arrow_both, im_arrow]
  exact r.cut_congr (r.graph_eq_map f)

theorem piece_graph {a} (ha : a :ₒ r.obj A ⟶ r.obj B) :
    r.piece (r.plus A B) a.graph = r.graph (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [← cut_graph, piece_cut, hom_arrow]

end Arrows
end Raw

end OAI.NumberTheory.BSD.RADCOM.Builder
