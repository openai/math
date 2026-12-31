module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Bend

/-!
# Windows for bending through finite leaves
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Octave

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)

namespace Tile

open _root_.MeasureTheory Fringe Fringe.Side

variable {O} (T : O.Tile) {a b t : ℝ}

theorem around {a} {w : Win} {t}
    (h : ∀ x ∈ T.zone, a < exp x * w (x-t)) :
    ∃ Y ∈ 𝓝 t, ∀ U : O.Tile, U.zone ⊆ Y → T.Tall U a w := by
  obtain ⟨X,Y,-,o,l,r,e⟩ := generalized_tube_lemma
    (s := T.zone) (t := {t}) isCompact_Icc isCompact_singleton
    (isOpen_lt (continuous_const (y := a)) ((Real.continuous_exp.comp continuous_fst).mul
      (w.smooth.continuous.comp (continuous_fst.sub continuous_snd))))
    (by rintro ⟨x,t⟩ ⟨hx,rfl⟩; exact h _ hx)
  exact ⟨Y,o.mem_nhds (r rfl),fun _ v _ x hx y hy => e (mk_mem_prod (l hx) (v hy))⟩

theorem wing (ha : 0 ≤ a) (h : a < b) {X : Set ℝ} (o : IsOpen X)
    (hx : T.zone ⊆ X) (t : ℝ) :
    ∃ (w : Win) (Y : Set ℝ), Y ∈ 𝓝 t ∧
      (∀ U : O.Tile, U.zone ⊆ Y → T.Tall U a w) ∧
      (∀ x, 0 < w x → x+t ∈ X ∧ exp (x+t)*w x ≤ b) := by
  have bp := ha.trans_lt h
  let f := Rise.wave b t bp.le
  have e (x) : exp (x+t) * f x = b := by
    change _ * (_ * _) = _
    rw [Real.exp_neg]
    field_simp
  obtain ⟨v,low,eq,out⟩ := shutter (show IsCompact T.zone from isCompact_Icc) o hx
  let w := (slide (-t) v).times f f.nn f.shape
  have form (x) : exp (x+t)*w x = v (x+t)*b := by
    rw [show w x = v (x+t)*f x by simp [w], mul_left_comm, e]
  have high (x) (u : x ∈ T.zone) : a < exp x * w (x-t) := by
    have g := form (x-t)
    rw [sub_add_cancel, eq x u, one_mul] at g
    rwa [g]
  obtain ⟨Y,n,y⟩ := T.around high
  refine ⟨w,Y,n,y,fun x z => ?_⟩
  have p := mul_pos (Real.exp_pos (x+t)) z
  rw [form] at p ⊢
  exact ⟨out (foot (pos_of_mul_pos_left p bp.le)),
    mul_le_of_le_one_left bp.le (low _)⟩

def wingtip (ha : 0 ≤ a) (t : ℝ) :=
  (Rise.wave a t ha).win (T.lo-t) (T.hi-t)

theorem tip_mass (ha : 0 ≤ a) (t : ℝ) (s : Side) :
    Tendsto (fun n => (T.wingtip ha t s n).mass / Fintype.card O.G)
      atTop (𝓝 (a * T.mass)) := by
  rw [← T.mass_at t a]
  exact ((Rise.wave a t ha).expense _ _ s).div_const _

theorem upper (ha : 0 ≤ a) (h : a * T.mass < b) (t : ℝ) :
    ∃ (w : Win), w.mass / Fintype.card O.G < b ∧
      ∃ Y ∈ 𝓝 t, ∀ U : O.Tile, U.zone ⊆ Y → T.Tall U a w := by
  obtain ⟨r,l,g⟩ := exists_between ((lt_div_iff₀ T.mass_pos).mpr h)
  obtain ⟨n,nf⟩ := ((T.tip_mass (ha.trans l.le) t outward).eventually
    (gt_mem_nhds ((lt_div_iff₀ T.mass_pos).mp g))).exists
  refine ⟨_,nf,T.around (fun x y => ?_)⟩
  rw [wingtip,Rise.out_eq _ _ _ ⟨sub_le_sub y.1 le_rfl,sub_le_sub y.2 le_rfl⟩]
  simp only [Rise.wave,sub_add_cancel,Real.exp_neg]
  exact lt_of_lt_of_eq l (by field_simp)

def Slim (Y : Set ℝ) (a : ℝ) (w : Win) : Prop :=
  ∀ z ∈ footprint w, ∀ y ∈ Y, z+y ∈ T.core ∧ exp (z+y)*w z < a

theorem lower (hb : 0 ≤ b) (h : b < a * T.mass) (t : ℝ) :
    ∃ (w : Win), b < w.mass / Fintype.card O.G ∧
      ∃ Y ∈ 𝓝 t, T.Slim Y a w := by
  obtain ⟨r,l,g⟩ := exists_between ((div_lt_iff₀ T.mass_pos).mpr h)
  have hp := (div_nonneg hb T.mass_pos.le).trans l.le
  obtain ⟨n,nf⟩ := ((T.tip_mass hp t inward).eventually
    (lt_mem_nhds ((div_lt_iff₀ T.mass_pos).mp l))).exists
  let w := T.wingtip hp t inward n
  let D := {p : ℝ × ℝ | p.1+p.2 ∈ T.core} ∩ {p : ℝ × ℝ | exp (p.1+p.2)*w p.1 < a}
  have o : IsOpen D := (isOpen_Ioo.preimage continuous_add).inter
    (isOpen_lt ((Real.continuous_exp.comp continuous_add).mul
      (w.smooth.continuous.comp continuous_fst)) continuous_const)
  have z : footprint w ×ˢ {t} ⊆ D := by
    rintro ⟨x,t⟩ ⟨y,rfl⟩
    obtain ⟨u,v⟩ := (Rise.wave _ _ hp).in_sub _ _ n y
    exact ⟨show x+_ ∈ T.core from ⟨sub_lt_iff_lt_add.mp u,lt_sub_iff_add_lt.mp v⟩,
      show exp _ * w x < a from lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (Rise.bound ..) (Real.exp_pos _).le)
        (by
          simp only [Rise.wave,Real.exp_neg]
          exact lt_of_eq_of_lt (by field_simp) g)⟩
  obtain ⟨_,Y,_,o,u,v,i⟩ := generalized_tube_lemma (compact_footprint _)
    isCompact_singleton o z
  exact ⟨w,nf,Y,o.mem_nhds (v rfl),fun _ x _ y => i (mk_mem_prod (u x) y)⟩

variable {T} {R U : O.Tile} {Y : Set ℝ} {w : Win}

theorem Slim.short (h : T.Slim Y a w) (s : U.zone ⊆ Y) (p : 0 ≤ a) : T.Short U a w where
  max x _ y hy := by
    rcases (w.nonneg (x-y)).eq_or_lt with z|z
    · rwa [← z,mul_zero]
    simpa using (h _ (foot z) y (s hy)).2.le
  alone k hk x hx y hy z := by
    have : -k = 0 := eq_zero (T := T) (U := T) rfl (h _ z _ (s hy)).1 (by
      rw [show x-y+k*v.period + y + ((-k:ℤ) : ℝ)*v.period = x by push_cast; ring]
      exact hx)
    omega

theorem Slim.obscure (h : T.Slim Y a w) (s : U.zone ⊆ Y) (f : T.Apart R) :
    R.Obscure U {T.mix U} w := by
  intro k e x hx y hy z
  apply f.miss (k := -k) (h _ z _ (s hy)).1
  · rwa [show x-y+k*v.period + y + ((-k:ℤ) : ℝ)*v.period = x by push_cast; ring]
  rw [mem_singleton_iff,mix,mix,div_mul_eq_mul_div,div_left_inj] at e
  rw [←e,zpow_neg,mul_inv_cancel_right]


end Tile
end Octave

namespace Octave.Tile
open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} [F.Oiled] {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}

theorem triangle {k : ℕ}
    (m : F.Pair A d i j) (l : F.Pair A d i k) (s : F.Pair A d j k)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b) :
    (V.key k).part (T.cable U A d i j (a+b)) ≤
      T.cable V A d i k a ⊔ U.cable V A d j k b := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply cable_le (((cable_solid l).sup (cable_solid s)).shut.comap _)
  rintro R S w f g y _ ⟨x,hx,rfl⟩
  obtain ⟨a',b',l',r',high⟩ := y.extra p
  obtain ⟨X,Y,lx,ly,cx,cy,z⟩ := generalized_tube_lemma
    (s := R.zone) (t := S.zone) isCompact_Icc isCompact_Icc
    (isOpen_lt (continuous_const (y := a'+b'))
      ((Real.continuous_exp.comp continuous_fst).mul
        (w.smooth.continuous.comp (continuous_fst.sub continuous_snd))))
    (fun _ h => high _ h.1 _ h.2)
  rw [Submodule.mem_comap]
  apply patch l.right.axis
  intro t _
  obtain ⟨u,N,hn,un,uh⟩ := R.wing pa l' lx cx t
  obtain ⟨v,M,hm,vn,vh⟩ := S.wing pb r' ly cy t
  refine ⟨_,inter_mem hn hm,fun Z e hz => ?_⟩
  have bend : Rail.Bend t (R.wire Z u) (S.wire Z v) (R.wire S w) := by
    apply bend_wire (X := X) (Y := Y) (a := a') (b := b') (g := Z.hue)
    · intro i h
      obtain ⟨x,y⟩ := wire_pos _ _ h
      rw [wire_val _ _ _ y]
      exact ⟨y,uh _ x⟩
    · intro i h
      obtain ⟨x,y⟩ := wire_pos _ _ h
      rw [wire_val _ _ _ y]
      exact ⟨y,vh _ x⟩
    · exact fun _ i _ j => le_of_lt (z (mk_mem_prod i j))
  have sub : F.box A (d - (R.wire S w).toll i j) ≤
      F.box A (d - (R.wire Z u).toll i k) ⊔ F.box A (d - (S.wire Z v).toll j k) := by
    rw [←Rail.flip_toll k i, ←Rail.flip_toll k j]
    exact l.left.toGood.tri F.oil l.right.here l.left.here s.left.here
      l.symm.ne s.symm.ne m.ne (Eventually.of_forall fun _ => bend.triad)
  obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp (sub hx)
  rw [←Key.mul_apply,map_add]
  apply Submodule.add_mem_sup
  · rw [mul_left_comm, ← mul_assoc]
    exact spawn f e (un _ (hz.trans inter_subset_left)) (Key.mem_part _
      (S.fits s.left (l.pay _).left.toGood hu))
  · rw [mul_comm (R.key i),mul_left_comm,←mul_assoc]
    exact spawn g e (vn _ (hz.trans inter_subset_right)) (Key.mem_part _
      (R.fits l.left (s.pay _).left.toGood hv))

end Octave.Tile
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
