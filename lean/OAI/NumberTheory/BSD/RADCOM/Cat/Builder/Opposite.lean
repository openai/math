module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayAPI
public import OAI.NumberTheory.BSD.RADCOM.Cat.Graph
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Image
public import Mathlib.Order.Interval.Set.Basic

/-!
Opposite sheet construction

Reverse arrows; dualize the cell cut lattices and exchange images and
preimages. This seed satisfies weak pullback by element calculus.
Barr representation thus yields an opposite sheet. Surjectivity
on arrows is verified by graphs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Opposite
open Sheet Ob Arr

variable {C D : Sheet} {A B : C.Ob}

abbrev Hom (A B : C.Ob) := B.Hom A

abbrev L (A : C.Ob) := (Set.Iic A.full)ᵒᵈ

def P (C : Sheet) : Preadd C.Ob Hom where
  id _ := 1
  comp g f := f.comp g
  plus := (· ⊞ ·)
  inl A B := ⟨A.fst B, ⟨rfl,rfl⟩⟩
  inr A B := ⟨A.snd B, ⟨rfl,rfl⟩⟩
  fst A B := ⟨A.inl B, ⟨rfl,rfl⟩⟩
  snd A B := ⟨A.inr B, ⟨rfl,rfl⟩⟩
  id_comp := Ob.Hom.comp_one
  comp_id := Ob.Hom.one_comp
  comp_assoc _ _ _ := rfl
  comp_add _ _ _ := Ob.Hom.add_comp ..
  add_comp _ _ _ := Ob.Hom.comp_add ..
  fst_inl _ _ := Ob.Hom.ext (fst_inl ..)
  fst_inr _ _ := Ob.Hom.ext (snd_inl ..)
  snd_inl _ _ := Ob.Hom.ext (fst_inr ..)
  snd_inr _ _ := Ob.Hom.ext (snd_inr ..)
  biprod _ _ := Ob.Hom.ext (inl_fst_add_inr_snd ..)


theorem full_le (u : L A) : u.1 ≤ A.full := u.2

def seed (C : Sheet) : Seed (P C) L where
  map f u := ⟨f.arr.comap u.1, (f.arr.comap_le_full _).trans (congrArg Ob.full f.on.src).le⟩
  comap f v := ⟨f.arr.map v.1, (f.arr.map_le_full _).trans (congrArg Ob.full f.on.tgt).le⟩
  gc f u v := (map_le_iff_le_comap (f.on.src.symm ▸ full_le v)).symm
  map_id u := Subtype.ext ((comap_id ..).trans (inf_eq_left.mpr (full_le u)))
  map_comp f g u := Subtype.ext (comap_comp (f.on.tgt.trans g.on.src.symm) _)
  map_zero _ _ _ := Subtype.ext (comap_zero_arr ..)
  map_sub f g u := by
    change f.arr.comap u.1 ⊓ g.arr.comap u.1 ≤ (f.arr - g.arr).comap u.1
    intro x hx
    rw [mem_comap]
    refine ⟨hx.1.1, ?_⟩
    rw [sub_apply (f.par g)]
    exact u.1.sub_mem hx.1.2 hx.2.2

theorem weakPB (C : Sheet) : (seed C).WeakPB := by
  intro A B T f g u v h
  change g.arr.comap v.1 ≤ f.arr.comap u.1 at h
  let i := A.inl B
  let j := A.inr B
  let d := i ⊚ f.arr - j ⊚ g.arr
  have hd : d :ₒ T ⟶ A ⊞ B := ⟨f.on.src, rfl⟩
  let W := i.map u.1 ⊔ j.map v.1 ⊔ d.map T.full
  refine ⟨A ⊞ B, (P C).fst A B, (P C).snd A B,
    ⟨W, sup_le (sup_le (i.map_le_full _) (j.map_le_full _)) (d.map_le_full _)⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change i.comap W = u.1
    refine le_antisymm ?_ ((map_le_iff_le_comap (full_le u)).mp
      (le_sup_left.trans le_sup_left))
    intro x hx
    have hx' : x ∈ A.full := hx.1
    obtain ⟨z,hz,_,⟨t,ht,rfl⟩,e⟩ := Cut.mem_sup.mp (show i x ∈ W from hx.2)
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Cut.mem_sup.mp hz
    have par : (i ⊚ f.arr).Par (j ⊚ g.arr) := ⟨f.on.src.trans g.on.src.symm,rfl⟩
    rw [show d t = i (f.arr t) - j (g.arr t) from sub_apply par t] at e
    have e₁ : a + f.arr t = x := by
      simpa [i,j, id_apply hx', id_apply (full_le u ha)] using congrArg (A.fst B) e
    have e₂ : b = g.arr t := by
      simpa [i,j, id_apply (full_le v hb), ← sub_eq_add_neg, sub_eq_zero]
        using congrArg (A.snd B) e
    have : t ∈ g.arr.comap v.1 := mem_comap.mpr ⟨by simpa using ht, e₂ ▸ hb⟩
    exact e₁ ▸ u.1.add_mem ha (h this).2
  · change v.1 ≤ j.comap W
    exact (map_le_iff_le_comap (full_le v)).mp (le_sup_right.trans le_sup_left)
  · apply Subtype.ext
    change d.comap W = T.full
    refine le_antisymm ((d.comap_le_full _).trans (congrArg Ob.full hd.src).le)
      ((map_le_iff_le_comap (congrArg Ob.full hd.src).ge).mp le_sup_right)

/-- A signed, transposed graph is the kernel of the copair
of identity and the function. -/
def cos (A : C.Ob) (f : C.Arr) : C.Cut := (A.id.copair f).ker

section
variable {f : C.Arr} (hf : f :ₒ B ⟶ A)
include hf

theorem cos_le : cos A f ≤ (A ⊞ B).full :=
  (ker_le_full _).trans (by simp [hf.src])

theorem mem_cos {x y : C.El} (hx : x ∈ A.full) :
    A.zip B x y ∈ cos A f ↔ x + f y = 0 := by
  simp [cos, mem_ker, hf.src, hf.tgt, id_apply hx]

theorem comap_cos : (A.inl B).comap (cos A f) = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  have : A.zip B x 0 ∈ cos A f := by rw [zip_zero_right]; exact hx.2
  simpa using (mem_cos hf hx.1).mp this

theorem cos_graph (y : C.El) : A.zip B (-f y) y ∈ cos A f :=
  (mem_cos hf (Cut.neg_mem _ (hf.apply_mem _))).mpr (neg_add_cancel _)

theorem map_cos : (A.snd B).map (cos A f) = B.full :=
  le_antisymm (map_le_full ..) fun y hy =>
    ⟨_, cos_graph hf y, by rw [snd_zip, id_apply hy]⟩

theorem eq_of_cos {g : C.Arr} (hg : g :ₒ B ⟶ A) (e : cos A f = cos A g) : f = g := by
  refine hf.ext hg fun y _ => ?_
  exact neg_add_eq_zero.mp ((mem_cos hg (Cut.neg_mem _ (hf.apply_mem y))).mp (e ▸ cos_graph hf y))
end

variable (F : (seed C).Display D) (h : F.Simulation)
include h

theorem cut_graph (f : Hom B A) (u : L ((P C).plus A B)) (e : u.1 = f.arr.graph) :
    F.cut u = cos (F.obj A) (F.arr f) := by
  have e' : u = (seed C).comap ((P C).copair ((P C).id A) f) ⊥ := by
    apply Subtype.ext
    rw [e, Arr.graph, Arr.im, f.on.src, Arr.pair, f.on.tgt]
    rfl
  rw [e', F.cut_comap, F.cut_bot, h.arr_copair, F.arr_id]; rfl

theorem arr_surj {g : D.Arr} (hg : g :ₒ F.obj B ⟶ F.obj A) : ∃ f : Hom B A, F.arr f = g := by
  obtain ⟨u,hu⟩ := h.cut_surj
    (show cos (F.obj A) g ≤ (F.obj ((P C).plus A B)).full by rw [h.obj_plus]; exact cos_le hg)
  have graph : A.IsGraph B u.1 := by
    refine ⟨u.2, ?_, ?_⟩
    · have : (seed C).comap ((P C).inl A B) u = ⊥ := by
        rw [← h.cut_inj, F.cut_comap, hu, F.cut_bot, h.arr_inl]
        exact comap_cos hg
      exact congrArg (fun v => v.1) this
    · have : (seed C).map ((P C).snd A B) u = ⊤ := by
        rw [← h.cut_inj, F.cut_map, hu, F.cut_top, h.arr_snd]
        exact map_cos hg
      exact congrArg (fun v => v.1) this
  obtain ⟨f,hf,e⟩ := graph.exists_arr
  let f' : Hom B A := ⟨f,hf⟩
  exact ⟨f', eq_of_cos (F.arr_on f') hg ((cut_graph F h f' u e.symm).symm.trans hu)⟩

theorem arr_inj (f g : Hom B A) (e : F.arr f = F.arr g) : f.arr = g.arr := by
  let u (f : Hom B A) : L ((P C).plus A B) := ⟨_, f.on.graph_le_full⟩
  have : u f = u g := by
    rw [← h.cut_inj, cut_graph F h f _ rfl, cut_graph F h g _ rfl, e]
  exact (graph_inj (f.par g)).mp (congrArg (fun v => v.1) this)

omit h
def flip (f : C.Arr) := F.arr (A := f.tgt) (B := f.src) ⟨f,f.on_self⟩

theorem flip_on (f : C.Arr) : flip F f :ₒ F.obj f.tgt ⟶ F.obj f.src :=
  F.arr_on _

theorem flip_eq {f : C.Arr} (hf : f :ₒ A ⟶ B) :
    flip F f = F.arr (A := B) (B := A) ⟨f,hf⟩ := by
  obtain ⟨rfl,rfl⟩ := hf
  rfl

theorem flip_zero (A B) : flip F (A.zero B) = (F.obj B).zero (F.obj A) :=
  F.arr_zero B A

theorem flip_add {f g : C.Arr} (p : f.Par g) : flip F (f + g) = flip F f + flip F g := by
  rw [flip_eq F (f := g) p.symm]
  exact F.arr_add (A := f.tgt) (B := f.src) ⟨f,f.on_self⟩ ⟨g,p.symm⟩

include h
theorem flip_comp (g f : C.Arr) : flip F (g ⊚ f) = flip F f ⊚ flip F g := by
  by_cases e : g.src = f.tgt
  · have hg : g :ₒ f.tgt ⟶ g.tgt := ⟨e,rfl⟩
    rw [flip_eq F hg]
    exact @Seed.Display.arr_comp _ _ _ _ _ _ _ _ _ F g.tgt f.tgt f.src
      ⟨f,f.on_self⟩ ⟨g,hg⟩
  · have : (flip F f).src ≠ (flip F g).tgt := by
      rw [(flip_on F f).src, (flip_on F g).tgt]
      exact fun he => e (h.obj_bij.1 he.symm)
    rw [comp_of_ne e, flip_zero, comp_of_ne this, (flip_on F f).tgt, (flip_on F g).src]

theorem flip_bij : Function.Bijective (flip F) := by
  constructor
  · intro f g e
    have hg : g :ₒ f.src ⟶ f.tgt := by
      constructor
      · apply h.obj_bij.1; rw [← (flip_on F f).tgt, e, (flip_on F g).tgt]
      · apply h.obj_bij.1; rw [← (flip_on F f).src, e, (flip_on F g).src]
    rw [flip_eq F f.on_self, flip_eq F hg] at e
    exact arr_inj F h _ _ e
  · intro g
    obtain ⟨B,e⟩ := h.obj_bij.2 g.src
    obtain ⟨A,d⟩ := h.obj_bij.2 g.tgt
    obtain ⟨f,rfl⟩ := arr_surj F h (show g :ₒ F.obj B ⟶ F.obj A from ⟨e.symm,d.symm⟩)
    exact ⟨_, flip_eq F f.on⟩

omit h
theorem exists_simulation (C : Sheet) :
    ∃ D, ∃ F : (seed C).Display D, F.Simulation ∧ F.obj 0 = 0 := by
  obtain ⟨D,F,hs,hz,-⟩ := (weakPB C).exists_simulation 0 (Subtype.ext Ob.full_zero.symm)
  exact ⟨D,F,hs,hz⟩

end Opposite

end OAI.NumberTheory.BSD.RADCOM.Builder
