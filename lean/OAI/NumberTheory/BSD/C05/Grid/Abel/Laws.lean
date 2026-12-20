module

public import OAI.NumberTheory.BSD.C05.Grid.Abel.API
public import OAI.NumberTheory.BSD.C05.Grid.Calls.OnCurve
import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport
import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Abel
open Calls ShaFiniteness ShaFiniteness.Stage

structure Geo (ι : Bool → Type) [∀ b, Finite (ι b)]
    (M : MarkAlg) {C : Stage} (k : C.Scalars Kalg) extends CurveGeo ι where
  dir {f : DFace ι} (hf : f.Curve) : ∃ b u, f.Direction b u
  point : ∃ f : DFace ι, f.Point
  conn (P : PCFace ι → Prop)
    (cut : ∀ (f g : PCFace ι) {w t}, f.val.Cuts g.val w t → (P f ↔ P g)) :
    (∃ f, P f) → ∀ f, P f
  width {X : GDiag M ι C} (hX : X.Reg k) (f : PCFace ι) (hf : f.val.Point)
    (bd : ∃ m, ∀ W, (X.cell f W).vol ≤ m) (W W') :
    (X.cell f W).vol = (X.cell f W').vol

variable {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg}

private theorem linear (φ : ℝ → ℝ) (hn : ∀ x, 0 ≤ φ x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → φ (x+y) = φ x + φ y)
    (x : ℝ) (hx : 0 ≤ x) :
    φ x = x * φ 1 := by
  have z : φ 0 = 0 := by simpa using ha 0 0 le_rfl le_rfl
  have h (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : φ (n*y) = n * φ y := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul,
        ha _ _ (mul_nonneg (Nat.cast_nonneg n) hy) hy, ih]
  have mono {x y} (hx : 0 ≤ x) (h : x ≤ y) : φ x ≤ φ y := by
    rw [← add_sub_cancel x y]
    rw [ha x (y-x) hx (sub_nonneg.mpr h)]
    exact le_add_of_nonneg_right (hn _)
  have nat (n : ℕ) := h 1 zero_le_one n
  simp only [mul_one] at nat
  by_contra ne
  obtain ⟨n,nb⟩ := Archimedean.arch (φ 1+1) (abs_pos.mpr (sub_ne_zero.mpr ne))
  rw [nsmul_eq_mul] at nb
  have lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx)
  have hi := (Nat.lt_floor_add_one (↑n*x)).le
  have a := mono (Nat.cast_nonneg _) lo
  have b := mono (mul_nonneg (Nat.cast_nonneg n) hx) hi
  rw [nat, h x hx] at a
  rw [← Nat.cast_add_one, nat, Nat.cast_add_one, h x hx] at b
  cash only [a, b, nb, mul_le_mul_of_nonneg_right lo (hn 1),
    mul_le_mul_of_nonneg_right hi (hn 1), (Nat.cast_nonneg n : (0 : ℝ) ≤ _)]

variable {f g : PCFace ι} {w : DWall ι} {b : Bool} {u : ι b → ℝ}
variable {X : GDiag M ι C} {m : ℝ}

private theorem sw_zero (u : ι b → ℝ) : sw u 0 = 0 := by
  simpa using sw_add u 0 0

private theorem source {t} {g : DFace ι} (h : f.val.Cuts g w t) : f.val.Curve :=
  f.2.antisymm (h.dim ▸ Nat.succ_pos _)

private def Slope (X : GDiag M ι C) (m : ℝ) (f : PCFace ι) : Prop :=
  ∀ W, (X.cell f W).vol = m * f.val.cap W

structure Guard (k : C.Scalars Kalg) (X : GDiag M ι C) : Prop where
  reg : X.Reg k
  tight : X.Tight
  bound : ∃ m : ℝ, ∀ f W, (X.cell f W).vol ≤ m * f.val.cap W

namespace Guard
variable (G : Geo ι M k) (h : Guard k X)

include h in
private theorem euler (τ : PTest M ι DFace.Tiny) : 0 ≤ (τ.row X).euler := by
  have a := h.reg.lex τ
  exact a.valid.defect_nonneg.trans_eq a.defect_eq_euler

include G h

private theorem point (hf : f.val.Point) (W W') :
    (X.cell f W).vol = (X.cell f W').vol := by
  apply G.width h.reg f hf
  obtain ⟨m,hm⟩ := h.bound
  exact ⟨_, fun T => (hm f T).trans_eq (congrArg (m * ·) (G.cap_point hf T))⟩

private theorem compare {t} (cut : f.val.Cuts g.val w t)
    {W} (e : f.val.cap W = g.val.b) (W') :
    (X.cell f W).vol = (X.cell g W').vol :=
  (Obj.Hom.vol_eq (h.tight f g cut W e)).trans
    (h.point G (CurveGeo.point (source cut) cut) W W')

private theorem vanishes (hf : f.val.Direction b u) {W} (hw : sw u W ≤ 0) :
    (X.cell f W).vol = 0 := by
  obtain ⟨m,hm⟩ := h.bound
  apply le_antisymm _ (Obj.vol_nonneg _)
  simpa only [G.cap_dir hf, max_eq_right hw, mul_zero] using hm f W

private theorem equal (hf : f.val.Direction b u)
    {W W'} (he : sw u W = sw u W') :
    (X.cell f W).vol = (X.cell f W').vol := by
  rcases le_or_gt (sw u W) 0 with hx|hx
  · rw [h.vanishes G hf hx, h.vanishes G hf (he.symm.trans_le hx)]
  obtain ⟨w,t,g,cut,e⟩ := G.cut_to hf hx
  let g' : PCFace ι := ⟨g,(CurveGeo.point hf.curve cut).tiny⟩
  refine Eq.trans (h.compare G (g := g') cut ?_ 0) (h.compare G cut ?_ 0).symm
  · change _ = g.b
    rw [G.cap_dir hf, G.cut hf cut, e, max_eq_left hx.le]
  · change _ = g.b
    rw [G.cap_dir hf, G.cut hf cut, e, ← he, max_eq_left hx.le]

private theorem subadd (hf : f.val.Direction b u)
    (U : DWidth ι) {V} (hy : 0 < sw u V) :
    (X.cell f (U+V)).vol ≤ (X.cell f U).vol + (X.cell f V).vol := by
  obtain ⟨w,t,g,cut,e⟩ := G.cut_to hf hy
  let g' : PCFace ι := ⟨g,(CurveGeo.point hf.curve cut).tiny⟩
  have q : f.val.cap V = g'.val.b := by
    change _ = g.b
    rw [G.cap_dir hf, G.cut hf cut, e, max_eq_left hy.le]
  have j := h.euler (.cut f g' w t cut U _ rfl)
  simp only [PTest.row, TestRow.euler] at j
  have p : sw u (U + t • w.cost) = sw u (U + V) := by rw [sw_add, sw_add, e]
  rw [← h.compare G cut q, h.equal G hf p] at j
  cash only [j]

private theorem add (hf : f.val.Direction b u)
    {U V} (hx : 0 ≤ sw u U) (hy : 0 ≤ sw u V) :
    (X.cell f (U+V)).vol = (X.cell f U).vol + (X.cell f V).vol := by
  rcases hx.eq_or_lt with hx|hx
  · rw [h.vanishes G hf hx.ge, zero_add]
    exact h.equal G hf (by rw [sw_add, ← hx, zero_add])
  rcases hy.eq_or_lt with hy|hy
  · rw [h.vanishes G hf hy.ge, add_zero]
    exact h.equal G hf (by rw [sw_add, ← hy, add_zero])
  apply (h.subadd G hf U hy).antisymm
  obtain ⟨w,hw⟩ := G.free hf.curve
  obtain ⟨w',alt⟩ := w.exists_alt
  obtain ⟨s,hs,r⟩ := G.thickness hf hw hx
  obtain ⟨t,ht,q⟩ := G.thickness hf hw hy
  let a : FLbl M ι := .wall w s
  let b' : FLbl M ι := .wall w' t
  have p : sw u a.deg = sw u U := by rw [FLbl.deg_wall _ hs.le, r]
  have p' : sw u b'.deg = sw u V := by rw [FLbl.deg_wall _ ht.le, ← alt.cost, q]
  have pp : sw u (a.deg + b'.deg) = sw u (U+V) := by rw [sw_add, sw_add, p, p']
  have j := h.euler (.pencil f a b' (.wall alt hs ht) 0 _ _ _
    (zero_add _) (zero_add _) rfl (add_comm _ _))
  simp only [PTest.row, TestRow.euler, Obj.vol_prod] at j
  rw [h.vanishes G hf (sw_zero u).le, h.equal G hf p, h.equal G hf p',
    h.equal G hf pp] at j
  cash only [j]

private theorem curve (hc : f.val.Curve) : ∃ m, Slope X m f := by
  obtain ⟨b,u,hf⟩ := G.dir hc
  obtain ⟨T,e⟩ : ∃ T, sw u T = 1 := by
    obtain ⟨_,_,_,_,e⟩ := G.cut_to hf zero_lt_one
    exact ⟨_,e⟩
  have a (x : ℝ) : sw u (x • T) = x := by rw [sw_smul, e, mul_one]
  let φ := fun x : ℝ => (X.cell f (x • T)).vol
  refine ⟨φ 1 / f.val.b, fun W => ?_⟩
  rw [G.cap_dir hf, ← mul_assoc, div_mul_cancel₀ _ (G.b_pos _).ne']
  rcases le_total (sw u W) 0 with hw|hw
  · rw [max_eq_right hw, mul_zero, h.vanishes G hf hw]
  rw [max_eq_left hw, mul_comm, h.equal G hf (a (sw u W)).symm]
  apply linear φ (fun _ => Obj.vol_nonneg _) _ _ hw
  intro x y hx hy
  dsimp only [φ]
  rw [add_smul]
  exact h.add G hf (by rw [a]; exact hx) (by rw [a]; exact hy)

private theorem cut_slope {t} (cut : f.val.Cuts g.val w t) : Slope X m f ↔ Slope X m g := by
  have hc := source cut
  have hg := CurveGeo.point hc cut
  obtain ⟨b,u,hf⟩ := G.dir hc
  have e : f.val.cap (t • w.cost) = g.val.b := by
    rw [G.cap_dir hf, max_eq_left (G.sw_pos hf cut).le, G.cut hf cut]
  constructor
  · intro s W
    rw [← h.compare G cut e W, s, e, G.cap_point hg]
  · intro s
    obtain ⟨n,s'⟩ := h.curve G hc
    have p := h.compare G cut e 0
    rw [s, s', e, G.cap_point hg] at p
    rwa [← mul_right_cancel₀ (G.b_pos _).ne' p]

theorem grid : ∃ m, X.Grid k m := by
  obtain ⟨f₀,h₀⟩ := G.point
  let f : PCFace ι := ⟨f₀,h₀.tiny⟩
  have hf : f.val.Point := h₀
  let m := (X.cell f 0).vol / f.val.b
  have s : Slope X m f := by
    intro W
    rw [h.point G hf W 0, G.cap_point hf, div_mul_cancel₀ _ (G.b_pos _).ne']
  have n := div_nonneg (X.cell f 0).vol_nonneg (G.b_pos f.val).le
  exact ⟨m, h.reg, n, G.conn (Slope X m) (fun _ _ => h.cut_slope G) ⟨f,s⟩⟩

end Guard
section Kernel
section
variable {A B D : C.Obj} {p : A ⟶ₒ B} {q : B ⟶ₒ D}

private theorem rk (h : p.LExact q) : q.rk + A.vol = B.vol := by
  have e := q.rk_add_len_ker
  rw [← h.2] at e
  change q.rk + p.rk = _ at e
  rwa [Obj.Hom.rk_of_injective h.1] at e

private theorem diff (h : p.Short q) : D.vol = B.vol - A.vol := by
  rw [← Obj.Hom.rk_of_surjective h.2.2, eq_sub_iff_add_eq]
  exact rk ⟨h.1,h.2.1⟩

private theorem tight_aux [C.Strict] (h : p.LExact q)
    (za : A.vol = 0) (e : B.vol = D.vol) :
    Function.Bijective q := by
  have r := rk h
  rw [za, add_zero] at r
  exact ⟨Obj.Hom.rk_eq_src.mp r, Obj.Hom.rk_eq_tgt.mp (r.trans e)⟩

private theorem kernel_aux {A' B' D' : C.Obj} {p' : A' ⟶ₒ B'} {q' : B' ⟶ₒ D'}
    (h : p.LExact q) (h' : p'.LExact q')
    {a : A ⟶ₒ A'} {b : B ⟶ₒ B'} {d : D ⟶ₒ D'}
    (hp : ∀ x, p' (a x) = b (p x)) (hq : ∀ y, q' (b y) = d (q y))
    (hb : Function.Bijective b) (hd : Function.Bijective d) :
    Function.Bijective a := by
  constructor
  · intro x y e
    exact h.1 (hb.1 (by rw [← hp, ← hp, e]))
  · intro x
    obtain ⟨y,e⟩ := hb.2 (p' x)
    have : q' (p' x) = 0 := by
      rw [← Obj.Hom.mem_ker, ← h'.2, Obj.Hom.mem_range]
      exact ⟨_,rfl⟩
    have v : q y = 0 := hd.1 (by rw [← hq, e, this, map_zero])
    rw [← Obj.Hom.mem_ker, ← h.2, Obj.Hom.mem_range] at v
    obtain ⟨z,r⟩ := v
    exact ⟨z, h'.1 (by rw [hp, r, e])⟩

end

variable [C.Strict] (G : Geo ι M k)
include G

private theorem tight (x : X.Grid k m) : X.Tight := by
  intro f g w t cut W e
  have hc := source cut
  have hg := CurveGeo.point hc cut
  obtain ⟨b,u,hf⟩ := G.dir hc
  have p := sub_add_cancel W (t • w.cost)
  apply tight_aux (x.toReg.cut f g cut p)
  · rw [G.cap_dir hf, G.cut hf cut] at e
    have e' := mul_left_cancel₀ (G.b_pos _).ne' e
    have z : sw u (W - t • w.cost) ≤ 0 := by
      rw [← add_le_add_iff_right (sw u (t • w.cost)), ← sw_add, p, zero_add, ← e']
      exact le_max_left _ _
    rw [x.vol, G.cap_dir hf, max_eq_right z, mul_zero, mul_zero]
  · rw [x.vol, x.vol, e, G.cap_point hg]

private theorem kernel {Y Z : GDiag M ι C} {n} {p : X ⟶ᵣ Y} {q : Y ⟶ᵣ Z}
    (h : p.LExact q) (y : Y.Grid k m) (z : Z.Grid k n) :
    ∃ s, X.Grid k s := by
  apply Guard.grid G
  refine ⟨.of_lexact h y.toReg z.toReg, ?_, m, ?_⟩
  · intro f g w t cut W e
    exact kernel_aux (h _) (h _) (p.naturality_res_apply cut.le W)
      (q.naturality_res_apply cut.le W) (tight G y f g cut W e) (tight G z f g cut W e)
  · intro f W
    exact le_trans (Obj.Hom.rk_of_injective (h ⟨f,W⟩).1).ge
      ((Obj.Hom.rk_le_tgt _).trans_eq (y.vol f W))

end Kernel

section Quotient

private def Vol (X : GDiag M ι C) (m : ℝ) : Prop :=
  ∀ f W, (X.cell f W).vol = m * f.val.cap W

variable (G : Geo ι M k)
include G

private theorem points (v : Vol X m) : AtPoints X m := by
  intro f hf W
  rw [v, G.cap_point hf, mul_comm]

private theorem curve (v : Vol X m) (hf : f.val.Direction b u) :
    OnCurve X f u m (flat m) :=
  ⟨hf, points G v, fun _ => by rw [v, G.cap_dir hf, flat, mul_comm m, mul_assoc]⟩

private theorem nonneg (v : Vol X m) : 0 ≤ m := by
  obtain ⟨f,hf⟩ := G.point
  have h := (X.cell ⟨f,hf.tiny⟩ 0).vol_nonneg
  rw [points G v _ hf] at h
  exact nonneg_of_mul_nonneg_right h (G.b_pos _)

variable [C.Strict] {Y Z : GDiag M ι C} {n : ℝ} {p : X ⟶ᵣ Y} {q : Y ⟶ᵣ Z}

omit G in
private theorem short (x : X.Grid k m) (τ : PTest M ι DFace.Tiny)
    (h : (τ.row X).euler = 0) : (τ.row X).Short :=
  have a := x.toReg.lex τ
  a.valid.defect_eq_zero.mp (a.defect_eq_euler.trans h)

private theorem quotient (x : X.Grid k m) (y : Y.Grid k n) (h : p.Short q) :
    Z.Grid k (n-m) := by
  have rel := y.toReg.rels.of_surjective (φ := q) (fun i => (h i).2.2)
  have v : Vol Z (n-m) := by
    intro f W
    rw [sub_mul, ← y.vol, ← x.vol]
    exact diff (h ⟨f,W⟩)
  refine ⟨Rep.reg_iff_lex.mpr ⟨rel, ?_⟩, nonneg G v, v⟩
  intro τ
  rcases DFace.tiny_iff.mp τ.base.2 with hf|hc
  · exact ((τ.vertical_short h).quot_short
      (short x τ ((points G x.vol).euler τ hf))
      (short y τ ((points G y.vol).euler τ hf))).lex
  · obtain ⟨b,u,hf⟩ := G.dir hc
    refine (curve G v hf).extend_lex ?_ G.toCurveGeo (fun _ hp => hp.tiny) rel τ rfl
    intro σ e hn
    exact ((σ.vertical_short h).quot_short
      (short x σ ((curve G x.vol hf).euler_zero G.toCurveGeo σ e hn))
      (short y σ ((curve G y.vol hf).euler_zero G.toCurveGeo σ e hn))).lex

end Quotient

theorem laws [C.Strict] (G : Geo ι M k) : MassLaws M ι k where
  tight := tight G
  criterion r t m h := Guard.grid G ⟨r,t,m,h⟩
  quotient := quotient G
  kernel := kernel G

end OAI.NumberTheory.BSD.C05.Abel
