module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EnoughFlat

/-!
# Tensoring a pencil by an object

API for `tensR`, `tensL`. Criteria for `Ready`: either biexact tensor;
or one factor is an exact module of flats, under right exactness
and enough flats. In that case tensoring it by *any* object still
gives an exact module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet} [C.Tensor] {F G : Pen T C}
variable {D : Set (HMat ℕ)} {a : HMat ℕ → C.Arr} {f : C.Arr} {X Y : C.Ob}

section
variable (F) (X)

@[simp] theorem tensR_supp : (F.tensR X).supp = F.supp := rfl
@[simp] theorem tensR_dom : (F.tensR X).dom = F.dom := rfl

@[simp, wt] theorem tensR_obj (u) :
    (F.tensR X).obj u = F.obj u * X := rfl

@[simp] theorem tensR_map (u v s) :
    (F.tensR X).map u v s = F.map u v s * X.id := rfl

theorem tensR_eq : F.tensR X = F.push X.tensorRight := rfl

@[simp] theorem tensL_supp : (F.tensL X).supp = F.supp := rfl
@[simp] theorem tensL_dom : (F.tensL X).dom = F.dom := rfl

@[simp, wt] theorem tensL_obj (u) :
    (F.tensL X).obj u = X * F.obj u := rfl

@[simp] theorem tensL_map (u v s) :
    (F.tensL X).map u v s = X.id * F.map u v s := rfl

theorem tensL_eq : F.tensL X = F.push X.tensorLeft := rfl

end

theorem Act.tensR (h : F.Act) (X : C.Ob) : (F.tensR X).Act :=
  h.pushT X.tensorRight

theorem Linear.tensR [C.Linear KB] [C.Compatible KB] (h : F.Linear) (X : C.Ob) :
    (F.tensR X).Linear :=
  h.pushT X.tensorRight

theorem Lex.tensR (h : F.Lex) (hx : X.Flat) : (F.tensR X).Lex := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorRight

theorem Ex.tensR (h : F.Ex) (hx : X.Flat) : (F.tensR X).Ex := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorRight

theorem RawLex.tensR (h : F.RawLex) (hx : X.Flat) : (F.tensR X).RawLex := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorRight

theorem RawEx.tensR (h : F.RawEx) (hx : X.Flat) : (F.tensR X).RawEx := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorRight

theorem HomOn.tensR (h : F.HomOn G a D) (hf : f :ₒ X ⟶ Y) :
    (F.tensR X).HomOn (G.tensR Y) (fun u => a u * f) D where
  on hu := by have := h.on hu; wt
  natural hu hv hs := by
    have := h.on hu
    have := h.on hv
    rwₒ [tensR_map, tensR_map, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id,
      h.natural hu hv hs]

theorem Act.tensL (h : F.Act) (X : C.Ob) : (F.tensL X).Act :=
  h.pushT X.tensorLeft

theorem Linear.tensL [C.Linear KB] [C.Compatible KB] (h : F.Linear) (X : C.Ob) :
    (F.tensL X).Linear :=
  h.pushT X.tensorLeft

theorem Lex.tensL (h : F.Lex) (hx : X.Flat) : (F.tensL X).Lex := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorLeft

theorem Ex.tensL (h : F.Ex) (hx : X.Flat) : (F.tensL X).Ex := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorLeft

theorem RawLex.tensL (h : F.RawLex) (hx : X.Flat) : (F.tensL X).RawLex := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorLeft

theorem RawEx.tensL (h : F.RawEx) (hx : X.Flat) : (F.tensL X).RawEx := by
  have : Fact X.Flat := ⟨hx⟩
  exact h.pushT X.tensorLeft

theorem HomOn.tensL (h : F.HomOn G a D) (hf : f :ₒ X ⟶ Y) :
    (F.tensL X).HomOn (G.tensL Y) (fun u => f * a u) D where
  on hu := by have := h.on hu; wt
  natural hu hv hs := by
    have := h.on hu
    have := h.on hv
    rwₒ [tensL_map, tensL_map, ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id,
      h.natural hu hv hs]

theorem Hom.tensR (h : F.Hom G a) (hf : f :ₒ X ⟶ Y) :
    (F.tensR X).Hom (G.tensR Y) (fun u => a u * f) :=
  HomOn.tensR h hf

theorem IsoOn.tensR (h : F.IsoOn G a D) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (F.tensR X).IsoOn (G.tensR Y) (fun u => a u * f) D :=
  ⟨h.toHomOn.tensR hf, fun hu => (h.isIso hu).mul hi⟩

theorem Iso.tensR (h : F.Iso G a) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (F.tensR X).Iso (G.tensR Y) (fun u => a u * f) :=
  IsoOn.tensR h hf hi

theorem Hom.tensL (h : F.Hom G a) (hf : f :ₒ X ⟶ Y) :
    (F.tensL X).Hom (G.tensL Y) (fun u => f * a u) :=
  HomOn.tensL h hf

theorem IsoOn.tensL (h : F.IsoOn G a D) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (F.tensL X).IsoOn (G.tensL Y) (fun u => f * a u) D :=
  ⟨h.toHomOn.tensL hf, fun hu => hi.mul (h.isIso hu)⟩

theorem Iso.tensL (h : F.Iso G a) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (F.tensL X).Iso (G.tensL Y) (fun u => f * a u) :=
  IsoOn.tensL h hf hi

theorem tens_isoOn (F : Pen T C) (X : C.Ob) (D) :
    (F.tensL X).IsoOn (F.tensR X) (fun u => X.swap (F.obj u)) D where
  on _ := by wt
  natural _ _ _ := (Ob.swap_nat_on (by wt) (F.map_on ..)).symm
  isIso _ := by wt

theorem tens_iso (F : Pen T C) (X : C.Ob) :
    (F.tensL X).Iso (F.tensR X) (fun u => X.swap (F.obj u)) :=
  tens_isoOn ..

section
variable [T.BasicLaws]

theorem tens_lex : (F.tensL X).Lex ↔ (F.tensR X).Lex :=
  ⟨fun h => (F.tens_isoOn X _).symm.lex_congr h rfl rfl,
    fun h => (F.tens_isoOn X _).lex_congr h rfl rfl⟩

theorem tens_ex : (F.tensL X).Ex ↔ (F.tensR X).Ex :=
  ⟨fun h => (F.tens_isoOn X _).symm.ex_congr h rfl rfl,
    fun h => (F.tens_isoOn X _).ex_congr h rfl rfl⟩
end

omit [C.Tensor] in
theorem Ex.mk' (hd : Domain F.supp F.dom) (ha : F.Act)
    (h : ∀ {u d s t}, u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → F.ExAt u d s t) :
    F.Ex :=
  ⟨{ hd, ha with lexAt := fun a b c d => (h a b c d).lexAt },
    fun a b c d => (h a b c d).epi⟩

section
variable [C.Reg] [C.RightExact] [C.EnoughFlat]

theorem ExAt.tensR_of_flat_tgt {u d s t} (h : F.ExAt u d s t)
    (hf : (F.obj (u+d+d)).Flat) (X : C.Ob) :
    (F.tensR X).ExAt u d s t := by
  rw [tensR_eq, push_exAt_iff _ trivial trivial trivial]
  exact h.mul_id_of_flat_tgt (by rwa [tgt_row]) X

theorem Ex.tensR_of_flat_tgt (h : F.Ex) (hf : F.All Ob.Flat) (X : C.Ob) :
    (F.tensR X).Ex :=
  .mk' h.toDomain (h.toAct.tensR X) fun hu ho hs hp =>
    (h.exAt hu ho hs hp).tensR_of_flat_tgt (hf (h.add_step (h.add_step hu ho hs) ho hs)) _

theorem RawEx.tensR_of_flat_tgt (h : F.RawEx) (hf : F.All Ob.Flat) (X : C.Ob) :
    (F.tensR X).RawEx := by
  refine { h.toGrid, h.toAct.tensR X with exists_ex := ?_ }
  · intro _ hi
    obtain ⟨q,s,t,hq,hp,he⟩ := h.exists_ex hi
    exact ⟨q,s,t,hq,hp, fun u hu => (he u hu).tensR_of_flat_tgt
      (hf (h.step (h.step hu hi hq.le) hi hq.le)) _⟩

theorem ExAt.tensL_of_flat_tgt {u d s t} (h : F.ExAt u d s t)
    (hf : (F.obj (u+d+d)).Flat) (X : C.Ob) :
    (F.tensL X).ExAt u d s t := by
  rw [tensL_eq, push_exAt_iff _ trivial trivial trivial]
  exact h.id_mul_of_flat_tgt (by rwa [tgt_row]) X

theorem Ex.tensL_of_flat_tgt (h : F.Ex) (hf : F.All Ob.Flat) (X : C.Ob) :
    (F.tensL X).Ex :=
  .mk' h.toDomain (h.toAct.tensL X) fun hu ho hs hp =>
    (h.exAt hu ho hs hp).tensL_of_flat_tgt (hf (h.add_step (h.add_step hu ho hs) ho hs)) _

theorem RawEx.tensL_of_flat_tgt (h : F.RawEx) (hf : F.All Ob.Flat) (X : C.Ob) :
    (F.tensL X).RawEx := by
  refine { h.toGrid, h.toAct.tensL X with exists_ex := ?_ }
  · intro _ hi
    obtain ⟨q,s,t,hq,hp,he⟩ := h.exists_ex hi
    exact ⟨q,s,t,hq,hp, fun u hu => (he u hu).tensL_of_flat_tgt
      (hf (h.step (h.step hu hi hq.le) hi hq.le)) _⟩
end

/-! ## Ready criteria -/

theorem Fits.of_flat (h : F.Lex) (hg : G.All Ob.Flat) : F.Fits G :=
  fun _ hu => ⟨h.tensR (hg hu), fun he => he.tensR (hg hu)⟩

theorem Fits.of_biexact [C.Biexact] (h : F.Lex) (G : Pen T C) : F.Fits G :=
  .of_flat h (fun _ _ => Ob.flat _)

theorem Fits.of_flat_tgt [C.Reg] [C.RightExact] [C.EnoughFlat] (h : F.Ex)
    (hf : F.All Ob.Flat) (G : Pen T C) : F.Fits G :=
  fun u _ =>
    have hh := h.tensR_of_flat_tgt hf (G.obj u)
    ⟨hh.toLex, fun _ => hh⟩

variable [C.Linear KB]

theorem Ready.symm (h : F.Ready G) : G.Ready F :=
  ⟨h.disjoint.symm, h.right, h.left, h.linear_right, h.linear_left, h.fits_right, h.fits_left⟩

theorem Ready.of_biexact [C.Biexact] (hd : Disjoint F.supp G.supp)
    (hf : F.Lex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear) :
    F.Ready G :=
  ⟨hd, hf, hg, lf, lg, .of_biexact hf _, .of_biexact hg _⟩

theorem Ready.of_flat (hd : Disjoint F.supp G.supp)
    (hf : F.Lex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (vf : F.All Ob.Flat) (vg : G.All Ob.Flat) :
    F.Ready G :=
  ⟨hd, hf, hg, lf, lg, .of_flat hf vg, .of_flat hg vf⟩

variable [C.Reg] [C.RightExact] [C.EnoughFlat]

theorem Ready.of_flat_left (hd : Disjoint F.supp G.supp)
    (hf : F.Ex) (hg : G.Lex) (lf : F.Linear) (lg : G.Linear)
    (vf : F.All Ob.Flat) :
    F.Ready G :=
  ⟨hd, hf.toLex, hg, lf, lg, .of_flat_tgt hf vf _, .of_flat hg vf⟩

theorem Ready.of_flat_right (hd : Disjoint F.supp G.supp)
    (hf : F.Lex) (hg : G.Ex) (lf : F.Linear) (lg : G.Linear)
    (vg : G.All Ob.Flat) :
    F.Ready G :=
  (Ready.of_flat_left hd.symm hg hf lg lf vg).symm

end OAI.NumberTheory.BSD.RADCOM.Pen
