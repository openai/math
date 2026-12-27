module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Pulse

/-! # Vertical elimination on compact stages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

open P3.Paired Depth Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore

variable {R : P2.Realization}

variable {X : ℤ → Shore R} {r : Radii}

structure Motif (L : Loom r X) (x : Blocks X) where
  diff : IsDiff x
  neg {n} : n ≤ 0 → IsZero (X n)
  tempo : Tempo x
  clear {t u} : r.a ≤ t → t + 7*r.T ≤ u → Along x t u
  reactor : Reactor L.stack
  d_cost (s : ℝ) : ChargedLo 0 (reactor.d s)
  zeta_potent (s : ℝ) : (reactor.zeta s).Potent
  F (t : ℝ) (p : Profile) (s : ℝ) (i : ℤ) :
    (waves X t p).term i ⟶ (L.stack.slot s).term i
  accrue_F {t p u q} (l : t ≤ u) (m : Profile.Below p q) s i :
    accrue X l m i ≫ F u q s i = F t p s i
  trunc t p {s v} (h : s ≤ v) i :
    F t p v i ≫ L.stack.slide v s i = F t p s i
  chain {t p u q} (h : Admits x t p u q) s i :
    h.dΓ i ≫ F u q s (i+1) = F t p s i ≫ reactor.d s i
  high t p {s v} (hs : r.a ≤ s) (h : s ≤ v) i :
    F t p v i ≫ L.take s v i = L.see s v t p i
  charge_F t {p} (hp : Profile.Tidy p) s : ChargedLo 0 (F t p s)

variable {s t u v : ℝ} {p q : Profile}
variable {L : Loom r X} {x : Blocks X}

namespace Motif

attribute [reassoc] accrue_F trunc chain high

variable (M : Motif L x)

include M in
lemma weather : Weather X := M.tempo.weather

include M in
lemma along {t u} (h : max r.a t + 7*r.T ≤ u) :
    Along x t u :=
  (M.clear (le_max_left ..) h).mono (le_max_right ..) le_rfl

lemma annotated : Annotated M.reactor :=
  .of_core L.stack_core M.d_cost

lemma potent : M.reactor.Potent :=
  potent_of_core L.stack_core M.annotated M.zeta_potent

lemma F_expand (t p) (hs : r.a ≤ s) (h : s ≤ v) (i) :
    M.F t p v i =
      M.F t p s i ≫ L.stack.slide s v i +
      L.see s v t p i ≫ L.add s v i := by
  rw [← M.trunc t p h i, ← M.high t p hs h i, assoc, assoc, ← comp_add,
    L.total_seat (by radii r) h, comp_id]

@[reassoc] lemma slide_F (l : t ≤ s) (p) (hs : r.a ≤ s) (v i) :
    M.F t p s i ≫ L.stack.slide s v i = M.F t p v i := by
  rcases le_total v s with h | h
  · exact M.trunc t p h i
  · rw [M.F_expand t p hs h, L.see_zero l, zero_comp, add_zero]

@[reassoc] lemma step_F (ht : r.a ≤ t)
    (l : t ≤ u) (m : Profile.Below p q) (i) :
    accrue X l m i ≫ M.F u q u i = M.F t p t i ≫ L.stack.slide t u i := by
  rw [accrue_F, M.slide_F le_rfl p ht]

@[reassoc] lemma jump_F (ht : r.a ≤ t)
    (h : Admits x t p u q) (i) :
    h.dΓ i ≫ M.F u q u (i+1) = M.F t p t i ≫ M.reactor.jump t u i := by
  rw [chain, Reactor.jump, ←assoc, M.slide_F le_rfl p ht]

end Motif

/-! ## Compact depth profiles -/

/-- A chosen compact local disk profile invariant under the paired
differential, at this point not requiring any quantitative deep
tightening (which will be used separately). -/
structure Stable (x : Blocks X) (p : Profile) : Prop where
  tidy : Profile.Tidy p
  spends (j : Tag) (n : ℤ) :
    (x.get j n).Spends (p n) (p (j.dst n))

lemma Stable.admits (h : Stable x p)
    (l : Along x t u) :
    Admits x t p u p :=
  ⟨fun _ _ => ⟨l _ _, h.spends _ _⟩⟩

lemma Motif.admits (M : Motif L x) (hp : Stable x p)
    (l : r.a ≤ t) (h : t + 7*r.T ≤ u) :
    Admits x t p u p :=
  hp.admits (M.clear l h)

namespace Loom

variable (L : Loom r X) (p : Profile)

/-- Vertical terms (depend on the disk profile). -/
abbrev chime : Slots (Fog R) :=
  weave (fun n => (basket ((flats X r.ell p).lane n) ((L.stack.slot r.ell).lane n)).pt)

def parts : Layers (flats X r.ell p) (L.stack.slot r.ell) (L.chime p) where
  lane _ := (basket _ _).fixed

lemma parts_row (n) : RowFrame ((L.parts p).lane n) :=
  .basket ..

lemma sunny : SunnySlots (L.chime p) :=
  .weave fun n => ((sunny_flats X _ _).lane n).basket (fun _ => le_rfl)

lemma easy_parts (hx : Weather X) (hp : Profile.Tidy p) :
    EasyFrame (L.parts p).lane :=
  .basket (hx.flats _ hp).easy.lane (L.easy_slot _).lane

lemma weft_chime (hx : Weather X) (hp : Profile.Tidy p) :
    Weft (L.chime p) :=
  .weave (L.easy_parts p hx hp).pt

end Loom

namespace Radii

variable (r : Radii)
lemma a_ell : r.a ≤ r.ell := by radii r
lemma ν_ell : r.ν ≤ r.ell := by radii r

end Radii

namespace Motif

variable (M : Motif L x) (hp : Stable x p)

include hp in
@[instance_reducible]
def loft : Loft M.reactor where
  start := r.ell
  base_le := r.ν_ell
  B := banks X
  P := flats X r.ell p
  X s := waves X s p
  slot := L.chime p
  seg := bord X r.ell p
  legs := L.parts p
  dB := dB x
  dB_sq := dB_sq x M.diff
  inc s := inc X s p
  seg_inc _ := bord_seat_inl ..
  F s := M.F s p s
  step hs h i :=
    ⟨_, accrue_inc X h (.refl p) i, M.step_F (r.a_ell.trans hs) h (.refl p) i⟩
  chain hs i :=
    let k := M.admits hp (r.a_ell.trans hs) le_rfl
    ⟨_, le_rfl, _, k.dΓ_inc i, M.jump_F (r.a_ell.trans hs) k i⟩
  more s := (strips X r.ell s).term
  highX h := (L.rig h p).seat
  highR h := (L.up r.ν_ell h).seat
  high_inc h i := by rw [L.rig_seat_inl, accrue_inc]
  high_slide h := L.up_seat_inl _ h
  high_lo h i := by rw [L.rig_seat_inl, M.step_F r.a_ell]
  high_F h i := by rw [L.rig_seat_snd, L.up_seat_snd, M.high _ _ r.a_ell h]

lemma outlay : (M.loft hp).Outlay where
  reactor := M.annotated
  X s := M.weather.waves s hp.tidy
  B := M.weather.banks
  P := M.weather.flats r.ell hp.tidy
  slot := L.weft_chime p M.weather hp.tidy
  seg := M.weather.bord r.ell hp.tidy
  legs := L.easy_parts p M.weather hp.tidy
  highX h := L.easy_rig_term M.weather h hp.tidy
  highR h := L.easy_up_term r.ν_ell h
  devB := M.tempo.sub
  inc s := M.weather.inc s hp.tidy
  F s := M.charge_F s hp.tidy s
  sunnyP := sunny_flats X r.ell p
  sunny := L.sunny p
  row := L.parts_row p
  int_seg := int_bord X r.ell p
  int_dB := whole_dB x
  int_inc s := whole_inc X s p
  lowB h := zero_banks (M.neg h)

/-- Vertical elimination. -/
abbrev vert := (M.loft hp).vert

lemma v_F (s i) : (M.vert hp).F s i = M.F s p s i := rfl
lemma v_inc (s i) : (M.vert hp).inc s i = inc X s p i := rfl
lemma v_seg (i) : (M.vert hp).seg i = (bord X r.ell p).seat i := rfl
lemma v_rep (i) : (M.vert hp).rep i = (L.parts p).seat i := rfl
lemma v_dB (i) : (M.vert hp).dB i = dB x i := rfl

lemma pad : (M.vert hp).d 0 = 0 :=
  (M.outlay hp).pad

@[reassoc] lemma F_qR (hs : r.a ≤ s) (i) :
    M.F s p s i ≫ (M.vert hp).qR s i =
      -(inc X s p i ≫ (M.vert hp).qB i) := by
  rcases le_total (M.vert hp).start s with h | h
  · rw [← M.v_F hp, (M.vert hp).F_qR h, v_inc]
  · rw [← (M.vert hp).slide_qR h, ← M.step_F_assoc hs h (.refl p) i,
      ← M.v_F hp, (M.vert hp).F_qR le_rfl, v_inc, comp_neg, accrue_inc_assoc]

end Motif
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
