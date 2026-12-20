module
public import OAI.NumberTheory.EllipticRank.Arrow.Chime

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Chime

abbrev mask (V : C.Obj) : Chime V :=
  { ua := fst (V:=V), ub := snd (V:=V), a := inl (V:=V), b := inr (V:=V) }

abbrev add (V : C.Obj) : Chime V :=
  { ua := fst (V:=V), ub := fst (V:=V), uc := fst (V:=V)
    a := inr (V:=V), b := inr (V:=V), c := -inr (V:=V) }

abbrev slide (V : C.Obj) (s t : AW V V) : Chime V :=
  { ua := fst (V:=V), ub := t.comp (fst (V:=V)), a := (inr (V:=V)).comp s, b := -inr (V:=V) }

abbrev square (V : C.Obj) : Chime V :=
  { ua := fst (V:=V), ub := fst (V:=V), ac := Knobs.id _, c := inr (V:=V), d := -inr (V:=V) }

variable [V.Whole] {a b c d : V ⟶ₕ V} {X Y : (Du V).Sub}

@[local simp] private theorem lift_fst :
    (Du V).byMap V (fst (V:=V)) = Hom.fst .. := rfl
@[local simp] private theorem lift_snd :
    (Du V).byMap V (snd (V:=V)) = Hom.snd .. := rfl
@[local simp] private theorem lift_inl :
    V.byMap (Du V) (inl (V:=V)) = Hom.inl .. := rfl
@[local simp] private theorem lift_inr :
    V.byMap (Du V) (inr (V:=V)) = Hom.inr .. := rfl

@[local simp] private theorem lift_neg {U : C.Obj} [U.Whole] (f : AW V U) :
    V.byMap U (-f) = -V.byMap U f := by
  apply Hom.ext; intro; apply El.raw_inj.mp; simp

theorem keeps (h : (mask V).Echo X Y a b c d) :
    (a.prod b).image X ≤ Y := by
  intro s y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
  convert h.mem x hx using 1
  ext <;> simp [answer,response]

theorem adds (h : (add V).Echo a.graph a.graph a b c d) : c = a+b := by
  apply Hom.ext
  intro x
  have he := h.mem (x.pair (a x)) (by simp)
  symm
  rw [←sub_eq_zero]; symm
  simpa [add,answer,response,← sub_eq_add_neg] using he

theorem slides {s t} (h : (slide V s t).Echo a.graph a.graph a b c d) :
    (V.byMap V s).comp a = b.comp (V.byMap V t) := by
  apply Hom.ext
  intro x
  have he := h.mem (x.pair (a x)) (by simp)
  rw [←sub_eq_zero]; symm
  simpa [slide,answer,response,byMap_comp _ V _ _ _,← sub_eq_add_neg] using he

theorem squares (h : (square V).Echo a.graph a.graph a b c d) : c.comp a = d.comp b := by
  apply Hom.ext
  intro x
  have he := h.mem (x.pair (a x)) (by simp)
  rw [←sub_eq_zero]; symm
  simpa [square,answer,response,← sub_eq_add_neg] using he

abbrev twice (V : C.Obj) (s : AW V V) : AW (Du (Du V)) (Du V) :=
  (snd (V:=Du V)) + (s.prod s).comp (fst (V:=Du V))

theorem keeps_plain (s : AW V V)
    (h : ((X.zone.prod X.zone).image (twice V s)).dim ≤ X.dim) :
    ((V.byMap V s).prod (V.byMap V s)).image X ≤ X := by
  let f := (Du (Du V)).byMap (Du V) (twice V s)
  let g := (V.byMap V s).prod (V.byMap V s)
  have on {u} (x y : (Du V).El u) : f (x.pair y) = y + g x := by
    apply El.raw_inj.mp
    rw [raw_byMap]
    simp [g,twice,fst,snd]
  have hx : X = f.image (X.prod X) := by
    apply Sub.eq_of_le_of_dim_ge
    · intro t y hy
      exact Hom.mem_image.mpr ⟨(El.pair 0 y),by simp [hy],by rw [on]; simp⟩
    · rw [Sub.dim_zone,zone_byMap_image]; exact h
  intro t y hy
  obtain ⟨x,hx',rfl⟩ := Hom.mem_image.mp hy
  rw [hx]
  exact Hom.mem_image.mpr ⟨x.pair 0,by simp [hx'],by rw [on,zero_add]⟩

theorem isGraph (h : X.zone.dim ≤ V.dim)
    (d : V.dim ≤ (X.zone.image (fst (V:=V))).dim) : X.IsGraph ⊤ := by
  rw [Sub.isGraph_iff,leAt_top,leAt_top]
  have dom : X.dom = ⊤ := by
    apply Sub.eq_of_le_of_dim_ge le_top
    rw [Sub.dim_top,Sub.dim_zone,Sub.zone_dom]
    exact d
  refine ⟨dom.ge,(Sub.eq_of_le_of_dim_ge bot_le ?_).ge⟩
  have k := X.dim_vert_add_dom
  rw [dom, Sub.dim_top, Sub.dim_zone X] at k
  rw [Sub.dim_bot]
  linarith only [k,h]

theorem active {e : G.R}
    (d : V.dim ≤ (a.graph.zone.image (snd (V:=V))).dim + e) :
    a.ker.dim ≤ e := by
  have r : a.range = (Hom.snd V V).image a.graph := by
    ext; simp [hx_mem,El.exists_pair]
  have k := a.dim_ker_add_range
  rw [r, Sub.dim_zone ((Hom.snd V V).image _)] at k
  rw [← lift_snd,zone_byMap_image] at k
  linarith only [k,d]

end Chime
end OAI.NumberTheory.EllipticRank.Arrow
