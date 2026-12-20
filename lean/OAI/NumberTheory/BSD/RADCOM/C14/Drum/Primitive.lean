module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

namespace Drum

class Primitives (W : Coh) [W.Here] : Prop where
  mono_ev {D : Drum W} (h : D.Good) {B : Box} {w} (hw : B.mass ≤ w) :
    (D.ev B w).Mono
  epi_ev {D : Drum W} (h : D.Good) {B : Box} {w} (hw : w ≤ B.mass) :
    (D.ev B w).Epi
  direct_ev {D : Drum W} (h : D.Good)
      {ι : Type} [Fintype ι] {B : ι → Box}
      (hd : Pairwise fun i j => (B i).band.Disj (B j).band)
      {w} (hw : ∑ i, (B i).mass = w) :
    Direct (W.H (D.T w)) (fun i => (D.ev (B i) w).im)
  mono_up {D : Drum W} (h : D.Good) {A B : Box} (hab : A ≤ B) (w) :
    (D.up A B w).Mono
  direct_up {D : Drum W} (h : D.Good)
      {ι : Type} [Fintype ι] {B : Box} {A : ι → Box} (ha : B.Split A) (w) :
    Direct (W.H (D.S B w)) (fun i => (D.up (A i) B w).im)
  del_low {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes)
      {w u} (hu : u ≤ w) {d} (hd : 0 ≤ d) {B : Box} (low : d ≤ B.lowDepth p (w-u)) :
    (W.place p).bredArr d (D.bdel p B w u) =
      ((W.place p).bred d (D.S B w)).zero ((W.place p).bred d (D.S B u))
  del_high {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes)
      {w u} (hu : u ≤ w) {B : Box} {d} (high : B.highDepth p (w-u) ≤ d) :
    W.bmass ((W.place p).bredArr d (D.bdel p B w u)).ker =
      W.d (D.S B w) - W.d (D.S B u)
  mono_cross {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
      {A B} (hab : Box.Cross p d B A) (w) :
    (D.cross p d A B w).Mono
  cross_of_le {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
      {A B} (hab : A ≤ B) (w) :
    D.cross p d A B w = (W.place p).bredArr d (D.bup A B w)
  cross_comp {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
      {A B C} (hb : Box.Cross p d C B) (ha : Box.Cross p d B A) (w) :
    D.cross p d B C w ⊚ D.cross p d A B w = D.cross p d A C w
  ev_cross {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
      {A B} (hab : Box.Cross p d B A) (w) :
    (W.place p).bredArr d (D.bev B w) ⊚ D.cross p d A B w = (W.place p).bredArr d (D.bev A w)
  del_cross {D : Drum W} (h : D.Good) {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
      {A B} (hab : Box.Cross p d B A) (q w u) :
    (W.place p).bredArr d (D.bdel q B w u) ⊚ D.cross p d A B w =
      D.cross p d A B u ⊚ (W.place p).bredArr d (D.bdel q A w u)
  extend {D : Drum W} (h : D.Good) {X} (x : W.Register X) :
    (D.extend X).Good
  cross_extend {D : Drum W} (h : D.Good) {X} (x : W.Register X)
      {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
      {A B} (hab : Box.Cross p d B A) (w) :
    (D.extend X).cross p d A B w = D.cross p d A B w * ((W.place p).bred d X).id

namespace Good

export Primitives (mono_ev epi_ev direct_ev mono_up direct_up del_low del_high
  mono_cross cross_of_le cross_comp ev_cross del_cross extend cross_extend)

attribute [wt] Primitives.mono_ev Primitives.epi_ev Primitives.mono_up
  Primitives.extend

end Good
end Drum

class DrumAPI : Prop where
  primitives (W : Coh) [W.Here] : Drum.Primitives W

attribute [instance] DrumAPI.primitives

namespace Drum.Good

variable {W : Coh} [W.Here] [BackAPI]
  {D : Drum W} (h : D.Good) {X : W.G.Back.Cut}
include h

@[wt] theorem regular_map_ev {B w} (x : W.Regular (D.S B w) X) :
    W.Regular (D.T w) ((D.ev B w).map X) :=
  x.map (by wt) (h.bev_on ..)

@[wt] theorem regular_comap_ev {w} (x : W.Regular (D.T w) X) (B) :
    W.Regular (D.S B w) ((D.ev B w).comap X) :=
  x.comap (by wt) (h.bev_on ..)

@[wt] theorem regular_map_up {A w} (x : W.Regular (D.S A w) X) (B) :
    W.Regular (D.S B w) ((D.up A B w).map X) :=
  x.map (by wt) (h.bup_on ..)

@[wt] theorem regular_comap_up {B w} (x : W.Regular (D.S B w) X) (A) :
    W.Regular (D.S A w) ((D.up A B w).comap X) :=
  x.comap (by wt) (h.bup_on ..)

@[wt] theorem regular_map_del {B w} (x : W.Regular (D.S B w) X) (p u) :
    W.Regular (D.S B u) ((D.del p B w u).map X) :=
  x.map (by wt) (h.bdel_on ..)

@[wt] theorem regular_comap_del {B u} (x : W.Regular (D.S B u) X) (p w) :
    W.Regular (D.S B w) ((D.del p B w u).comap X) :=
  x.comap (by wt) (h.bdel_on ..)

@[wt] theorem regular_map_trim {w} (x : W.Regular (D.T w) X) (p u) :
    W.Regular (D.T u) ((D.trim p w u).map X) :=
  x.map (by wt) (h.btrim_on ..)

@[wt] theorem regular_comap_trim {u} (x : W.Regular (D.T u) X) (p w) :
    W.Regular (D.T w) ((D.trim p w u).comap X) :=
  x.comap (by wt) (h.btrim_on ..)

theorem cost_map_up [DrumAPI] {A w} (x : W.Regular (D.S A w) X)
    {B} (hab : A ≤ B) :
    W.cost (D.S B w) ((D.up A B w).map X) ≤ W.cost (D.S A w) X := by
  have z := x.cost_map_le (h.bundle_S ..) (h.bup_on A B w)
  rw [← up, (h.mono_up hab w).ker, inf_bot_eq, W.cost_bot, zero_add] at z
  exact z

theorem cost_nonneg [DrumAPI] {B : Box} {w} (hw : B.mass ≤ w)
    (x : W.Regular (D.S B w) X) :
    0 ≤ W.cost (D.S B w) X := by
  have z := x.cost_map_le (h.bundle_T _) (h.bev_on ..)
  rw [← ev, (h.mono_ev hw).ker, inf_bot_eq, W.cost_bot, zero_add] at z
  exact le_trans ((h.regular_map_ev x).cost_nonneg (h.neutral _)) z

omit [BackAPI] in
theorem mono_lup [DrumAPI] {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
    {A B} (hab : A ≤ B) (w) :
    ((W.place p).bredArr d (D.bup A B w)).Mono := by
  rw [← h.cross_of_le hp hd hab]
  exact h.mono_cross hp hd (.of_le hab) w

end Drum.Good
end OAI.NumberTheory.BSD.RADCOM.C14
