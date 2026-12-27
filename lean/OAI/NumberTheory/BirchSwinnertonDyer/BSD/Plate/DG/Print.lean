module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trunc

/-!
# Printing the structure on Betti cohomology

A filtered complex (with W and F) compares on cohomology to
a complex with conjugation. Use this to define the three filtrations
on the target.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate


namespace DG
open Function
open scoped ComplexConjugate

/-- Filtered complex with comparison on cohomology to a space with
conjugation. -/
structure Print (A B : DG) [Module ℂ A] [A.Linear ℂ] [Module ℂ B] where
  W : ℤ → A.Sub
  F : ℤ → A.Sub
  [wn : ∀ i, (W i).Linear ℂ]
  [fn : ∀ i, (F i).Linear ℂ]
  route : A.H.Hom B
  linear : route.Linear ℂ
  bar : B.Hom B
  anti : bar.Semilinear (starRingEnd ℂ)
  invol : Involutive bar

namespace Print

attribute [instance] wn fn

variable {A A' A'' B B' B'' : DG}
  [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
  (P : Print A B)

/-- The triple induced by a print. -/
def ink : B.MH where
  W i := (A.decal P.W i).map P.route
  F i := (P.F i).hIm.map P.route
  G i := ((P.F i).hIm.map P.route).comap P.bar
  linear_w _ := Sub.linear_map P.linear
  linear_f _ := Sub.linear_map P.linear
  linear_g i := by
    let : ((P.F i).hIm.map P.route).Linear ℂ := Sub.linear_map P.linear
    exact Sub.linear_comap P.anti

theorem mem_G {i y} : y ∈ P.ink.G i ↔ P.bar y ∈ P.ink.F i := Iff.rfl

theorem bar_G {i y} : P.bar y ∈ P.ink.G i ↔ y ∈ P.ink.F i := by
  rw [P.mem_G, P.invol]

theorem route_W (inj : Injective P.route) (i x) :
    P.route x ∈ P.ink.W i ↔ x ∈ A.decal P.W i :=
  ⟨by rintro ⟨y, hy, e⟩; exact inj e ▸ hy,
    fun h => ⟨x, h, rfl⟩⟩

theorem route_F (inj : Injective P.route) (i x) :
    P.route x ∈ P.ink.F i ↔ x ∈ (P.F i).hIm :=
  ⟨by rintro ⟨y, hy, e⟩; exact inj e ▸ hy,
    fun h => ⟨x, h, rfl⟩⟩

variable [Module ℂ A'] [A'.Linear ℂ] [Module ℂ B'] [B'.Linear ℂ]
  (Q : Print A' B')

theorem into {k} (f : A.Hom A' k) {g : B.Hom B' k}
    (w : ∀ i, ∀ x ∈ P.W i, f x ∈ Q.W (i-k))
    (h : ∀ i, ∀ x ∈ P.F i, f x ∈ Q.F i)
    (e : ∀ x, Q.route (f.H x) = g (P.route x))
    (b : ∀ y, Q.bar (g y) = g (P.bar y)) :
    P.ink.Into Q.ink g := by
  have F (i y) (hy : y ∈ P.ink.F i) : g y ∈ Q.ink.F i := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨f.H x, f.hIm (h i) hx, e x⟩
  constructor
  · rintro i _ ⟨x, hx, rfl⟩
    refine ⟨f.H x, ?_, e x⟩
    exact map_decal f.H (fun j z hz _ => by
      rw [← sub_sub]
      exact f.hIm (w _) hz) x hx
  · exact fun i y => F i y
  · intro i y hy
    change g y ∈ Q.ink.G i
    rw [Q.mem_G, b]; exact F i _ hy

theorem product [Module ℂ A''] [A''.Linear ℂ] [Module ℂ B''] [B''.Linear ℂ]
    (R : Print A'' B'') (p : A.Pair A' A'') {q : B.Pair B' B''}
    (w : ∀ i j, ∀ x ∈ P.W i, ∀ y ∈ Q.W j, p x y ∈ R.W (i+j))
    (h : ∀ i j, ∀ x ∈ P.F i, ∀ y ∈ Q.F j, p x y ∈ R.F (i+j))
    (e : ∀ x y, R.route (p.H x y) = q (P.route x) (Q.route y))
    (b : ∀ x y, R.bar (q x y) = q (P.bar x) (Q.bar y)) :
    P.ink.Product Q.ink R.ink q := by
  have F : ∀ i j, ∀ x ∈ P.ink.F i, ∀ y ∈ Q.ink.F j, q x y ∈ R.ink.F (i+j) := by
    rintro i j _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨p.H x y, p.hIm (h i j) hx hy, e x y⟩
  constructor
  · rintro i j _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨p.H x y, p.decal w hx hy, e x y⟩
  · exact F
  · intro i j x hx y hy
    change q x y ∈ R.ink.G _
    rw [R.mem_G, b]; exact F i j _ hx _ hy

/-- The print complex really yields a real mixed Hodge structure
with adapted Hodge filtration. -/
structure Vivid : Prop where
  bijective : Bijective P.route
  good : P.ink.Good
  real_w (i y) : y ∈ P.ink.W i → P.bar y ∈ P.ink.W i
  adapted (i) : (P.F i).Adapted

theorem Vivid.swap {P : Print A B} (h : P.Vivid) :
    P.ink.Into P.ink.swap P.bar :=
  ⟨fun i y => h.real_w i y, fun _ _ => P.bar_G.mpr, fun _ _ => P.mem_G.mp⟩

/-- Compare with a mixed-Hodge-complex model of the target. -/
theorem of_model (M : A'.MH) (good : M.coh.Good)
    (adapted : ∀ p, (M.F p).Adapted)
    (f : A.H.Hom A'.H)
    (w : ∀ i, (P.W i).Along (M.W i) f)
    (h : ∀ i, (P.F i).Along (M.F i) f)
    (c : A'.Hom A') (bij : Bijective c)
    (cw : ∀ i, ∀ x ∈ M.W i, c x ∈ M.W i)
    (cg : ∀ i x, c x ∈ M.F i ↔ x ∈ M.G i)
    (e : A'.H.Hom B) (be : Bijective e)
    (ce : ∀ x, P.bar (e x) = e (c.H x))
    (r : ∀ x, P.route x = e (f x)) :
    P.Vivid := by
  have bf := (w 0).bijective
  have br : Bijective P.route := by
    have : ⇑P.route = e ∘ f := funext r
    rw [this]; exact be.comp bf
  have W i x : e x ∈ P.ink.W i ↔ x ∈ M.coh.W i := by
    obtain ⟨x, rfl⟩ := bf.2 x
    rw [← r, P.route_W br.1]
    exact (decal_of_along f w _).symm
  have F i x : e x ∈ P.ink.F i ↔ x ∈ M.coh.F i := by
    obtain ⟨x, rfl⟩ := bf.2 x
    rw [← r, P.route_F br.1]
    exact ((h i).mem x).symm
  have G i x : e x ∈ P.ink.G i ↔ x ∈ M.coh.G i := by
    rw [P.mem_G, ce, F]
    exact (along_of_bijective bij (cg i)).mem x
  have E : M.coh.hodge.Reflects P.ink.hodge e := ⟨W, F, G⟩
  refine ⟨br, (E.good_iff (map_add e) be).mp good, ?_, fun i =>
    (h i).adapted.mpr (adapted i)⟩
  intro i y
  obtain ⟨x, rfl⟩ := be.2 y
  rw [W, ce, W]
  exact c.decal cw

namespace Vivid
variable {P} (h : P.Vivid) {n i : ℤ} {y : B}
include h

theorem f_top (e : P.F n = ⊤) : P.ink.F n = ⊤ := by
  change (P.F n).hIm.map P.route = _
  rw [e, Sub.hIm_top, Sub.map_top, Hom.range_eq_top]
  exact h.bijective.2

omit h in
theorem f_bot (e : P.F n = ⊥) : P.ink.F n = ⊥ := by
  change (P.F n).hIm.map P.route = _
  rw [e, Sub.hIm_bot, Sub.map_bot]

theorem w_mem (e : P.W (n-i) = ⊤) (dy : B.Deg i y) : y ∈ P.ink.W n := by
  obtain ⟨x, rfl⟩ := h.bijective.2 y
  rw [P.route_W h.bijective.1, (P.route.deg_of₀ h.bijective.1 dy).mem_decal, e, Sub.hIm_top]
  exact Sub.mem_top

theorem w_zero (e : P.W (n-i) = ⊥) (dy : B.Deg i y) :
    y ∈ P.ink.W n → y = 0 := by
  obtain ⟨x, rfl⟩ := h.bijective.2 y
  rw [P.route_W h.bijective.1, (P.route.deg_of₀ h.bijective.1 dy).mem_decal, e,
    Sub.hIm_bot, Sub.mem_bot]
  rintro rfl; exact map_zero _

theorem lift_f (dy : B.Deg i y) (hy : y ∈ P.ink.F n) :
    ∃ a ca, a ∈ P.F n ∧ A.Deg i a ∧ P.route (A.cl a ca) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨a, ca, ha, da, rfl⟩ := Sub.hIm_deg hx (P.route.deg_of₀ h.bijective.1 dy)
  exact ⟨a, ca, ha, da, rfl⟩

theorem lift_w (dy : B.Deg i y) (hy : y ∈ P.ink.W n) :
    ∃ a ca, a ∈ P.W (n-i) ∧ A.Deg i a ∧ P.route (A.cl a ca) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have dx := P.route.deg_of₀ h.bijective.1 dy
  obtain ⟨a, ca, ha, da, rfl⟩ := Sub.hIm_deg (dx.mem_decal.mp hx) dx
  exact ⟨a, ca, ha, da, rfl⟩

end Vivid
end Print
end DG

end BSD.Plate

/-!
# Weight bounds from filtration bounds
-/

namespace BSD.Plate

namespace DG

variable {A B : DG} [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
  {x : A} {y : B} {i p q n : ℤ}

theorem MH.w_bound_fg {M : A.MH} (h : M.hodge.Half)
    (f : ∀ a ∈ M.F (p+1), A.Deg i a → a = 0)
    (g : ∀ a ∈ M.G (q+1), A.Deg i a → a = 0)
    (le : p+q ≤ n) (dx : A.Deg i x) :
    x ∈ M.W n := by
  have via (j) (hj : j ≤ n) : x ∈ M.hodge.W j → x ∈ M.hodge.W n :=
    fun hx => h.w_mono hj hx
  have go (j) : x ∈ M.hodge.W j → x ∈ M.hodge.W n := by
    induction j using Int.inductionOn' (b := n) with
    | zero => exact fun h => h
    | pred _ _ _ => exact via _ (by omega)
    | succ j hj ih =>
      intro hx
      obtain ⟨_,hab,c,hc,e⟩ := Submodule.mem_sup.mp (h.opp (j+1) (p+1) hx)
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hab
      have hb : b ∈ M.hodge.G (q+1) := h.g_anti (by omega) hb.2
      have e' := congrArg (A.part i) e
      rw [dx.eq,map_add,map_add,
          f _ ((M.F (p+1)).part_mem ha.2 i) (deg_part ..),
          g _ ((M.G (q+1)).part_mem hb i) (deg_part ..),zero_add,zero_add] at e'
      rw [add_sub_cancel_right] at hc
      apply ih
      rw [← e']
      exact (M.W j).part_mem hc i
  obtain ⟨j,hj⟩ := h.w_top
  exact go j (by rw [hj]; trivial)

namespace Print.Vivid

variable {P : Print A B} (h : P.Vivid)
include h

theorem f_zero (v : (P.F p).dg.Vanishes i) (dy : B.Deg i y) (hy : y ∈ P.ink.F p) : y = 0 := by
  obtain ⟨a,c,m,d,rfl⟩ := h.lift_f dy hy
  have e : a = 0 := congrArg (P.F p).ι (v (x := ⟨a,m⟩) (Sub.dg_deg.mpr d))
  subst a
  rw [cl_zero,map_zero]

theorem g_zero (v : (P.F p).dg.Vanishes i) (dy : B.Deg i y) (hy : y ∈ P.ink.G p) : y = 0 :=
  P.invol.injective ((h.f_zero v (P.bar.deg₀ dy) hy).trans (map_zero _).symm)

theorem w_bound (v : (P.F (p+1)).dg.Vanishes i) (le : 2*p ≤ n) (dy : B.Deg i y) :
    y ∈ P.ink.W n :=
  MH.w_bound_fg h.good.toHalf (fun _ m d => h.f_zero v d m) (fun _ m d => h.g_zero v d m) (by omega) dy

end Print.Vivid
end DG

end BSD.Plate

namespace BSD.Plate

namespace DG.Sub

open Function
variable {A B C D : DG} {s : A.Sub} {t : B.Sub} {u : C.Sub}
  {x y : A} {i j : ℤ}

/-- A filtered complex strictly realizes a step via a cohomology identification.
No linearity of this identification is built into the predicate. -/
structure Tracks (s : A.Sub) (t : B.Sub) (f : A.H → B) : Prop where
  bijective : Bijective f
  mem (x : A.H) : f x ∈ t ↔ x ∈ s.hIm
  adapted : s.Adapted

namespace Tracks

variable {f : A.H → B} (h : s.Tracks t f)
include h

theorem congr {g : A.H → B} (e : ∀ x, f x = g x) : s.Tracks t g :=
  funext e ▸ h

theorem apply {x} (hx : x ∈ s.hIm) : f x ∈ t := (h.mem _).mpr hx

theorem cl_mem (hx : x ∈ s) (cx : A.Cycle x) : f (A.cl x cx) ∈ t :=
  h.apply (s.cl_hIm cx hx)

theorem qi (e : t = ⊤) : s.ι.QI :=
  qi_iff.mpr ⟨h.adapted,top_unique fun _ _ => (h.mem _).mp (e.symm ▸ mem_top)⟩

theorem lift {b} (hb : b ∈ t) : ∃ a ca, a ∈ s ∧ f (A.cl a ca) = b := by
  obtain ⟨z,rfl⟩ := h.bijective.2 b
  obtain ⟨a,ca,ha,rfl⟩ := mem_hIm.mp ((h.mem z).mp hb)
  exact ⟨a,ca,ha,rfl⟩

theorem equal_top (tail : s ≤ A.tail i) (hx : x ∈ s) (hy : y ∈ s)
    (dx : A.Deg i x) (dy : A.Deg i y) (cx : A.Cycle x) (cy : A.Cycle y)
    (e : f (A.cl x cx) = f (A.cl y cy)) :
    x = y := by
  obtain ⟨a,ha,da,g⟩ := h.adapted.lift_deg (s.sub_mem hx hy)
    ((cl_eq ..).mp (h.bijective.1 e)) (dx.sub dy)
  have z := tail ha (i-1) (by omega)
  rw [da.eq] at z
  rw [z,map_zero] at g
  exact sub_eq_zero.mp g.symm

theorem pre {g} (l : u.Along s g) :
    u.Tracks t (fun x => f (g x)) :=
  ⟨h.bijective.comp l.bijective, fun x => (h.mem _).trans (l.mem x), l.adapted.mpr h.adapted⟩

theorem shift {g} (l : s.Along u g) (k : C.H → B) (e : ∀ x, k (g x) = f x) :
    u.Tracks t k := by
  have b : Bijective (k ∘ g) := (show k ∘ g = f from funext e).symm ▸ h.bijective
  refine ⟨(Bijective.of_comp_iff _ l.bijective).mp b, fun z => ?_, l.adapted.mp h.adapted⟩
  obtain ⟨x,rfl⟩ := l.bijective.2 z
  rw [e,h.mem,l.mem]

theorem post {g : B → C} (b : Bijective g) (e : ∀ x, g x ∈ u ↔ x ∈ t) :
    s.Tracks u (fun x => g (f x)) :=
  ⟨b.comp h.bijective, fun x => (e _).trans (h.mem x), h.adapted⟩

theorem along {k} (l : u.Tracks t k) (g : A.H → C.H)
    (e : ∀ x, k (g x) = f x) : s.Along u g := by
  have b : Bijective (k ∘ g) := (show k ∘ g = f from funext e).symm ▸ h.bijective
  exact ⟨(l.bijective.of_comp_iff' _).mp b, fun x => by rw [← l.mem,e,h.mem],
    iff_of_true h.adapted l.adapted⟩

theorem maps {v : D.Sub} {k} (l : u.Tracks v k)
    (p : A.Hom C i) (g : B → D)
    (m : ∀ x ∈ s, p x ∈ u)
    (e : ∀ x, g (f x) = k (p.H x)) (b) (hb : b ∈ t) :
    g b ∈ v := by
  obtain ⟨x,rfl⟩ := h.bijective.2 b
  rw [e,l.mem]
  exact p.hIm m ((h.mem x).mp hb)

end Tracks

theorem Tracks.lift_deg {f : A.H.Hom B} (h : s.Tracks t f)
    {b} (hb : b ∈ t) (db : B.Deg i b) :
    ∃ a ca, a ∈ s ∧ A.Deg i a ∧ f (A.cl a ca) = b := by
  obtain ⟨z,rfl⟩ := h.bijective.2 b
  obtain ⟨a,ca,ha,da,rfl⟩ := hIm_deg ((h.mem z).mp hb) (f.deg_of₀ h.bijective.1 db)
  exact ⟨a,ca,ha,da,rfl⟩

theorem tracks_map (g : A.H.Hom B i) (b : Bijective g) (ad : s.Adapted) :
    s.Tracks (s.hIm.map g) g := by
  refine ⟨b, fun x => ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩, ad⟩
  rintro ⟨y,hy,e⟩
  exact b.1 e ▸ hy

end DG.Sub

end BSD.Plate

namespace BSD.Plate.DG.Print.Vivid

variable {A B : DG} [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
    {P : Print A B} (h : P.Vivid)
include h

theorem tracks (i) : (P.F i).Tracks (P.ink.F i) P.route :=
  Sub.tracks_map P.route h.bijective (h.adapted i)

end BSD.Plate.DG.Print.Vivid

end OAI.NumberTheory.BirchSwinnertonDyer
