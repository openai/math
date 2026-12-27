module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Cloth

/-!
# Vertical classes in K

The map `red` sends a normalized vertical class to K by placing it in
horizontal degree zero.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark

namespace Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {d : ℤ}

def pale (F : C ⥤ D) : Light C d →ₗ[ℚ] Light D d :=
  (run F).restrict (fun {_} hx => light_run F hx)

theorem flatExists (C : Type 1) [Category.{0} C] :
    ∃ F : C ⥤ C, ∀ d x, At d x → aug x = 0 → push F x = 0 := by
  cases isEmpty_or_nonempty C
  · rename_i hempty
    refine ⟨𝟭 C, fun _ x _ _ => ?_⟩
    suffices x = 0 by simp [this]
    clear * - x hempty
    induction x using Row.ind with
    | tile n p => exact isEmptyElim (p.obj 0)
    | _ => simp_all
  · rename_i h; obtain ⟨X⟩ := h
    exact ⟨(Functor.const C).obj X, fun _ x h e => by rw [h.push_const, e, zero_smul]⟩

end Paint

namespace Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {d : ℤ}

def vstrip (A : Aces C) : Row C →ₗ[ℚ] A.Canvas :=
  (strip 0).comp (push A.bare)


theorem vstrip_tone (A : Aces C) {x} (h : At d x) (hx : Cured x) :
    A.vstrip x ∈ A.tone d := by
  apply tone_strip
  rw [Nat.cast_zero, sub_zero]
  exact ⟨h.push _, hx.push _, trivial⟩

theorem vstrip_δ (A : Aces C) (x) : δ (A.vstrip x) = A.vstrip (bd x) := by
  simp [vstrip, δ_strip_zero, push_bd]

theorem vstrip_lap (A : Aces C) (x : Cy C d) (hx : Cured x.val) :
    A.vstrip x ∈ A.lap d :=
  mem_lap.mpr ⟨A.vstrip_tone (at_cy _) hx, by rw [vstrip_δ, bd_cy, map_zero]⟩

def buffer (A : Aces C) (F : C ⥤ C) : V C d →ₗ[ℚ] A.K d :=
  (wash ..).map (A.tank _) ((A.vstrip.comp cure).comp (LinearMap.id - push F))
    (by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_cy.mp hx
      change A.vstrip (cure (x - push F x)) ∈ A.lap d
      have h := ha.sub (ha.push F)
      exact mem_lap.mpr ⟨A.vstrip_tone h.cure (h.cured_cure (by simp)),
        by rw [vstrip_δ, ← cure_bd, map_sub, ← push_bd, hb]; simp⟩)
    (by
      rintro _ ⟨x,hx,rfl⟩
      change At _ x at hx
      have h := hx.sub (hx.push F)
      refine ⟨_, A.vstrip_tone h.cure (h.cured_cure (by simp)), ?_⟩
      rw [vstrip_δ, ← cure_bd, map_sub, ← push_bd]; rfl)

/-- Contribution from normalized vertical homology. -/
def red (A : Aces C) : Light C d →ₗ[ℚ] A.K d :=
  (buffer A (flatExists C).choose).comp (Light C d).subtype

theorem red_mark (A : Aces C) (x : Cy C d) (hx : Cured x.val) :
    A.red ⟨mark x,light_mark x hx⟩ = ink ⟨A.vstrip x, A.vstrip_lap x hx⟩ := by
  unfold red buffer
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, mark, Ringlet.map_mkH, ink,
    LinearMap.sub_apply, LinearMap.id_coe, id_eq,
    (flatExists C).choose_spec _ _ (at_cy x) hx.1, sub_zero, hx.2]

theorem OK.draft_vstrip {F} (hf : A.OK B F) (x) :
    hf.draft (A.vstrip x) = B.vstrip (push F x) := by
  simp [vstrip, draft_strip, push_push, hf.bare_on]

theorem OK.map_red {F} (hf : A.OK B F) (x : Light C d) :
    hf.map (A.red x) = B.red (pale F x) := by
  obtain ⟨x,hx,rfl⟩ := light_rep x
  let y : Cy D d := ⟨push F x, push_cy F x.property⟩
  have hy : Cured y.val := hx.push F
  rw [red_mark _ _ hx, map_ink]
  change _ = B.red ⟨mark y,light_mark y hy⟩
  rw [red_mark _ _ hy]
  simp [draft_vstrip, y]

def vertex (A : Aces C) (X Y : C) : A.K 0 :=
  A.red ⟨spot X - spot Y, by simp [mem_light]⟩

theorem vertex_zero (A : Aces C) {X Y} (f : X ≅ Y) : A.vertex X Y = 0 := by
  simp [vertex, spot_iso f]
  exact map_zero (A.red (d := 0))

@[simp] theorem OK.map_vertex {F} (hf : A.OK B F) (X Y) :
    hf.map (A.vertex X Y) = B.vertex (F.obj X) (F.obj Y) := by
  rw [vertex, vertex, hf.map_red]
  congr 1; apply Subtype.ext
  change run F (spot _ - spot _) = _
  simp

def loop (A : Aces C) {X : C} (f : X ≅ X) : A.K 1 :=
  A.red ⟨spin f, light_spin _⟩

@[simp] theorem OK.map_loop {F} (hf : A.OK B F) {X : C} (f : X ≅ X) :
    hf.map (A.loop f) = B.loop (F.mapIso f) := by
  rw [loop, loop, hf.map_red]
  congr 1; apply Subtype.ext; exact run_spin ..

theorem vertex_rep (A : Aces C) (X Y) : ∃ x : A.lap 0,
    x.val = A.vstrip (point X - point Y) ∧ A.vertex X Y = ink x := by
  let x : Cy C 0 := ⟨point X - point Y, mem_cy.mpr ⟨(at_point _).sub (at_point _), by simp⟩⟩
  have e : spot X - spot Y = mark x := by rw [spot, spot, ← map_sub]; rfl
  have hz : Cured x.val := by simp [Cured,x]
  refine ⟨_, ?_, (congrArg A.red (Subtype.ext e)).trans (red_mark A x hz)⟩
  rfl

end Aces
end BSD.P6.PathMark
end
end

/-!
# Products in rational cube K-theory

The product of two classes in horizontal degree zero is represented by their
vertical external product. The theorem `OK.tex_red` gives this identity after
applying a functor that preserves short sequences.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark

namespace Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {d e f : ℤ}

def lightOuter (h : d+e=f) : Light C d →ₗ[ℚ] Light D e →ₗ[ℚ] Light (C × D) f :=
  h ▸ restrictPair outer _ _ _ (fun x hx y hy => by
    simp only [mem_light] at *
    simp [cure_outer,hx.1,hx.2,hy.2])

@[simp] theorem lightOuter_val (x : Light C d) (y : Light D e) :
    (lightOuter rfl x y).val = outer x y := rfl

end Paint

namespace Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {d e f : ℤ}

theorem cloth_vstrip (d : ℤ) (x y) :
    cloth d (A.vstrip x) (B.vstrip y) = (A.duo B).vstrip (cross x y) := by
  simp [vstrip, cloth_strip _ (Split.std 0 0), hem, weave_apply,
    cross_push, push_push, loom_bare]

theorem knot_red (h : d+e=f) (x : Light C d) (y : Light D e) :
    knot h (A.red x) (B.red y) = (A.duo B).red (lightOuter h x y) := by
  subst f
  obtain ⟨x,hx,rfl⟩ := light_rep x; obtain ⟨y,hy,rfl⟩ := light_rep y
  rw [red_mark _ _ hx,red_mark _ _ hy,knot_ink]
  let z : Cy (C × D) (d+e) := ⟨_,cross_cy x.property y.property⟩
  have hz : Cured z.val := hx.cross hy
  change _ = (A.duo B).red ⟨mark z,light_mark z hz⟩
  rw [red_mark _ _ hz]; simp [cloth_vstrip,z]


theorem OK.tex_red {F} (hf : (A.duo B).OK S F) (h : d+e=f) (x : Light C d) (y : Light D e) :
    hf.tex h (A.red x) (B.red y) = S.red (pale F (lightOuter h x y)) := by
  rw [OK.tex_apply, knot_red, hf.map_red]

theorem cloth_point_left {x} (hx : x ∈ B.tone d) (X) :
    cloth 0 (A.vstrip (point X)) x = (sectR A B X).draft x := by
  refine tone_ind hx ?_ (by simp) ?_
  · intro k y _
    have s : Split 0 k k := ⟨zero_add _⟩
    simp [vstrip, cloth_strip _ s, hem, OK.draft_strip, weave_apply,
      point_cross, push_push, loom_point_left]
  · intro x y h g; simp [h,g]

theorem cloth_point_right {x} (hx : x ∈ A.tone d) (Y) :
    cloth d x (B.vstrip (point Y)) = (sectL A B Y).draft x := by
  refine tone_ind hx ?_ (by simp) ?_
  · intro k y _
    simp [vstrip, cloth_strip _ (Split.std k 0), hem, OK.draft_strip, weave_apply,
      cross_point, push_push, loom_point_right]
  · intro x y h g; simp [h,g]

theorem vertex_knot (X X') (y : B.K d) :
    knot (zero_add d) (A.vertex X X') y = (sectR A B X).map y - (sectR A B X').map y := by
  obtain ⟨y,rfl⟩ := ink_rep y
  obtain ⟨x,h,e⟩ := vertex_rep A X X'
  rw [e,knot_ink, OK.map_ink, OK.map_ink, ← map_sub]
  congr 1; apply Subtype.ext
  simp [h, cloth_point_left y.property.1]

theorem knot_vertex (x : A.K d) (Y Y') :
    knot (add_zero d) x (B.vertex Y Y') = (sectL A B Y).map x - (sectL A B Y').map x := by
  obtain ⟨x,rfl⟩ := ink_rep x
  obtain ⟨y,h,e⟩ := vertex_rep B Y Y'
  rw [e,knot_ink, OK.map_ink, OK.map_ink, ← map_sub]
  congr 1; apply Subtype.ext
  simp [h, cloth_point_right x.property.1]

theorem OK.tex_vertex_left {F} (hf : (A.duo B).OK S F) (X X') (y : B.K d) :
    hf.tex (zero_add d) (A.vertex X X') y =
    ((sectR A B X).comp hf).map y - ((sectR A B X').comp hf).map y := by
  rw [OK.tex_apply, vertex_knot, map_sub, OK.map_map, OK.map_map]

theorem OK.tex_vertex_right {F} (hf : (A.duo B).OK S F) (x : A.K d) (Y Y') :
    hf.tex (add_zero d) x (B.vertex Y Y') =
    ((sectL A B Y).comp hf).map x - ((sectL A B Y').comp hf).map x := by
  rw [OK.tex_apply, knot_vertex, map_sub, OK.map_map, OK.map_map]

def void (C : Type 1) [Category.{0} C] : Aces C where
  short _ _ := False

open Rail in
theorem OK.iso {F G} (hf : A.OK B F) (hg : A.OK B G) (e : F ≅ G) :
    hf.map (d := d) = hg.map := by
  let V := void Rail
  have hs : (V.duo A).OK B (slide e) := by
    apply ok_duo (fun _ _ _ _ _ _ h => False.elim h)
    rintro (_|_)
    · rwa [slide_west]
    · rwa [slide_east]
  apply LinearMap.ext; intro x
  have h := (OK.tex_vertex_left hs west east x).symm
  rw [OK.map_eq _ hf (slide_west e), OK.map_eq _ hg (slide_east e),
    vertex_zero V span, map_zero, LinearMap.zero_apply] at h
  exact sub_eq_zero.mp h

theorem OK.square {C' D' E' : Type 1} [Category.{0} C'] [Category.{0} D'] [Category.{0} E']
    {A' : Aces C'} {B' : Aces D'} {S' : Aces E'} {F F' G H J}
    (hf : (A.duo B).OK S F) (hf' : (A'.duo B').OK S' F')
    (hg : A.OK A' G) (hh : B.OK B' H) (hj : S.OK S' J)
    (comm : F ⋙ J ≅ G.prod H ⋙ F') (h : d+e=f) (x : A.K d) (y : B.K e) :
    hj.map (hf.tex h x y) = hf'.tex h (hg.map x) (hh.map y) := by
  rw [OK.tex_apply, OK.tex_apply, knot_map, OK.map_map, OK.map_map,
    OK.iso _ ((hg.prod hh).comp hf') comm]

end Aces
end BSD.P6.PathMark
end
end

end OAI.NumberTheory.BirchSwinnertonDyer
