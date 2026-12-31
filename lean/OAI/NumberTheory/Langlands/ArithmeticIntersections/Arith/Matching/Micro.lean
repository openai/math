module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesTilt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ShortExactA.Three

/-!
# Amplifying by small cuts

Inside a high bundle Y, let X be a tilted subobject represented by
a high bundle. A reduction to fresh torsion followed by a compression
on the generic side maps Y, after neutral amplification, to an
"understood" target; X maps onto it. Iterate until all but a prescribed
amount of the degree of X has been extracted.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Matching

variable {R : Arith} [Ready R] (r : R.Radix)

private theorem transport {A : Ac} [Abel A] {X Y Z X' Y' Z' : A}
    {f : Mor X Y} {g : Mor Y Z} (h : Mor.Epic (f ≫ₐ g)) {f' : Mor X' Y'}
    (i : IsoA X X') (j : IsoA Y Y') (k : IsoA Z Z')
    (e : f ≫ₐ j.hom = i.hom ≫ₐ f') :
    ∃ g' : Mor Y' Z', Mor.Epic (f' ≫ₐ g') := by
  refine ⟨j.inv ≫ₐ g ≫ₐ k.hom, Mor.Epic.of_seq (f := i.hom) ?_⟩
  rw [← Mor.seq_assoc, ← e, Mor.seq_assoc,j.hom_inv_seq,← Mor.seq_assoc]
  exact h.seq k.hom_epic

private theorem generic_project [PowerAPI] {X Y : R.C} (f : Mor X Y) :
    ∃ b w : R.N, len R.N b = 1 ∧ len R.N w = R.rk f.range.obj ∧
      ∃ p : Mor (R.η (Y ⊗ₒ R.nObj b)) (R.η (R.nObj w)),
        Mor.Epic (R.η.map (f ▷ₐ R.nObj b) ≫ₐ p) := by
  have h := Rich.compresses_nG R
  have := h.neBot
  obtain ⟨b,hb,w,p,hp⟩ := ((batteryFilter.mass _).and
    (h.row_some (Basy.gen _) (R.exact.map_monic f.range.incl_monic))).exists
  refine ⟨b,w,hb,?_,?_⟩
  · rw [← h.mass, ← (len _).iso hp.iso,len_tObj,h.mass,hb,mul_one]; rfl
  have ht : Mor.Epic ((R.η.map f ▷ₐ R.nGen b) ≫ₐ p) := by
    rw [← f.factor_incl, AF.map_seq, wr_seq, Mor.seq_assoc]
    exact ((tRight_exact _).map_epic (R.exact.map_epic f.factor_epic)).seq hp.epic
  let ei (U : R.G) := (tLeft U).iso (R.nGenericIso.app b).symm
  obtain ⟨q,hq⟩ := transport ht (ei _) (ei _) (R.nGenericIso.app w).symm
    (f' := R.η.map f ▷ₐ R.η (R.nObj b))
    ((wr_seq_wl ..).trans (wl_seq_wr ..).symm)
  exact transport hq (R.ηT.mul ..) (R.ηT.mul ..) (.refl _) (R.ηT.mul_nat_right ..)

private theorem specialize {T : R.C} (hT : (Map.id R).IsFresh T)
    (s : (Map.id R).Spec)
    {X Y Z : R.C} (f : Mor X Y) {p : Mor (R.η Y) (R.η Z)}
    (hp : Mor.Epic (R.η.map f ≫ₐ p)) :
    ∃ q : Mor (T ⊗ₒ Y) (T ⊗ₒ Z), R.signPair.Cover ((T ◁ₐ f) ≫ₐ q) := by
  let T' : (Map.id R).Disj := ⟨T,hT⟩
  have h := (s.measured.left_exact T').map_epic hp
  rw [AF.map_seq] at h
  obtain ⟨q,hq⟩ := transport (A := R.C)
    (show Mor.Epic ((Map.id R).disjIncl.map _ ≫ₐ (Map.id R).disjIncl.map _) from h)
    (s.tensor T' _) (s.tensor T' _) (s.tensor T' _) (s.tensor_nat (aid T') f)
  have := (hT.tensor X).toIsTorsion
  exact ⟨q,hq,slopeGE_torsion ..⟩

omit [Ready R] in
private theorem reduction {T : R.C} (hT : (Map.id R).IsFresh T)
    (s : (Map.id R).Spec) {t : ℝ} (z : r.Sheet t T) :
    ∃ (i : Mor (r.slot (-t) z.V) z.obj) (q : Mor z.obj T), ShortExactA i q := by
  let T' : (Map.id R).Disj := ⟨T,hT⟩
  let a : IsoA (R.η (r.l (-t))) (R.η (tUnit R.C)) :=
    (r.v.lineBundle (-t)).iso.trans R.unit.iso.symm
  let k : IsoA (r.l (-t) ⊗ₒ T) T :=
    (tBraid ..).trans
     ((s.tensor T' (r.l (-t))).symm.trans
      (((Map.id R).disjIncl.iso ((s.act.left T').iso a)).trans
       ((s.tensor T' _).trans (tRUnit _))))
  let e := (r.v.lineMul (neg_add_cancel t)).trans r.v.lineUnit
  let j := (tAssoc _ _ z.obj).symm.trans (((tRight _).iso e).trans (tLUnit _))
  refine ⟨(r.l (-t) ◁ₐ r.bin t z.S) ≫ₐ j.hom,j.inv ≫ₐ (r.l (-t) ◁ₐ z.q) ≫ₐ k.hom,
    (R.exact_left _ z.seq).of_iso (.refl _) j k ?_ ?_⟩
  · exact (Mor.aid_seq _).symm
  · exact (j.hom_inv_seq _).symm

variable {r} {t : ℝ} {X Y Z : R.C}

/-- A pass through a target. -/
def Pass (f : Mor X Y) (Z : R.C) : Prop :=
  ∃ q : Mor Y Z, R.signPair.Cover (f ≫ₐ q)

theorem Pass.change {X' Y' : R.C} {f : Mor X Y} (h : Pass f Z)
    {f' : Mor X' Y'} (e : IsoA X X') (j : IsoA Y Y')
    (sq : f ≫ₐ j.hom = e.hom ≫ₐ f') (hx : SlopeGE 0 X') :
    Pass f' Z := by
  obtain ⟨q,hq⟩ := h
  refine ⟨j.inv ≫ₐ q,R.signPair.cover_cancel e.hom _ ?_ hx⟩
  rwa [← Mor.seq_assoc, ← sq, Mor.seq_assoc, j.hom_inv_seq]

theorem Pass.flatten {a b : R.N} {f : Mor X Y}
    (h : Pass ((f ▷ₐ R.nObj a) ▷ₐ R.nObj b) Z)
    (hx : SlopeGE 0 X) :
    Pass (f ▷ₐ R.nObj (a ⊗ₒ b)) Z :=
  h.change (tAssoc ..) (tAssoc ..) (tAssoc_nat₁ ..) (SlopeGE.act R hx _)

theorem Pass.after {X' : R.C} {i : Mor X' X} {f : Mor X Y}
    (h : Pass (i ≫ₐ f) Z) (hx : SlopeGE 0 X) : Pass f Z := by
  obtain ⟨q,hq⟩ := h
  rw [Mor.seq_assoc] at hq
  exact ⟨q,R.signPair.cover_cancel i _ hq hx⟩

private theorem pass_fresh [IsBundle X] (h : SlopeGE t X) (ht : 0 ≤ t)
    {T : R.C} (hT : (Map.id R).IsFresh T)
    (s : (Map.id R).Spec) (z : r.Sheet t T)
    (f : Mor X Y) {p : Mor (R.η Y) (R.η Z)}
    (hp : Mor.Epic (R.η.map f ≫ₐ p)) :
    Pass (f ▷ₐ z.obj) (T ⊗ₒ Z) := by
  have hk := (r.pitch_slot (-t) z.V).ge.tensor h
  rw [neg_add_cancel] at hk
  obtain ⟨i,q,hq⟩ := reduction r hT s z
  obtain ⟨u,hu⟩ := specialize hT s f hp
  have h₁ : Pass (z.obj ◁ₐ f) (T ⊗ₒ Z) := by
    refine ⟨(q ▷ₐ Y) ≫ₐ u, ?_⟩
    rw [← Mor.seq_assoc, wl_seq_wr, ← wr_seq_wl, Mor.seq_assoc]
    exact R.signPair.cover_seq (R.signPair.cover (R.exact_right X hq) hk) hu
  exact h₁.change (tBraid ..) (tBraid ..) (tBraid_nat ..)
    (SlopeGE.act R (h.anti ht) _)

/-- Bracket presentation. -/
def Bracket (r : R.Radix) (t : ℝ) (a : R.N) (T : R.C) : Prop :=
  ∃ (i : Mor (R.nObj a) (r.slot t a)) (q : Mor (r.slot t a) T), ShortExactA i q

variable {a : R.N}

theorem Bracket.deg (h : Bracket r t a X) : R.deg X = len R.N a * t := by
  obtain ⟨_,_,h⟩ := h
  exact r.slot_presentation t h

omit [Ready R] in
theorem bracket_of_short {A B : R.C} {i : Mor A B} {q : Mor B X}
    (h : ShortExactA i q)
    (e : IsoA A (R.nObj a)) (j : IsoA B (r.slot t a)) :
    Bracket r t a X :=
  ⟨e.inv ≫ₐ i ≫ₐ j.hom,j.inv ≫ₐ q,
    h.of_iso e j (.refl _) (by simp) (by simp)⟩

theorem Bracket.amp (h : Bracket r t a X) (b : R.N) :
    Bracket r t (a ⊗ₒ b) (X ⊗ₒ R.nObj b) := by
  obtain ⟨_,_,h⟩ := h
  exact bracket_of_short (R.exact_right (R.nObj b) h) (.refl _) (tAssoc ..)

/-- Amplified pass of degree d. -/
def Gain (r : R.Radix) (t : ℝ) (f : Mor X Y) (d : ℝ) : Prop :=
  ∃ (b a : R.N) (T : R.C), len R.N b = 1 ∧ Pass (f ▷ₐ R.nObj b) T ∧
    Bracket r t a T ∧ R.deg T = d

theorem Gain.after {d : ℝ} {X' : R.C} {i : Mor X' X} {f : Mor X Y}
    (h : Gain r t (i ≫ₐ f) d) (hx : SlopeGE 0 X) : Gain r t f d := by
  obtain ⟨b,a,T,hb,h,k⟩ := h
  rw [wr_seq] at h
  exact ⟨b,a,T,hb,h.after (SlopeGE.act R hx _),k⟩

section

variable [PowerAPI] [TileAPI] [Map.SpecAPI] (r)

theorem gain_one [IsBundle X] (ht : 0 ≤ t) (f : Mor X Y) (hx : SlopeGE t X) :
    Gain r t f (R.rk f.range.obj * t) := by
  obtain ⟨T,hT,z,hz⟩ := r.exists_sheet t 1 ht zero_le_one
  obtain ⟨b,w,hb,hw,p,hp⟩ := generic_project f
  have h : Pass ((f ▷ₐ R.nObj b) ▷ₐ R.nObj z.V) (T ⊗ₒ R.nObj w) :=
    pass_fresh (X := X ⊗ₒ R.nObj b) (SlopeGE.act R hx _) ht hT (Map.id R).specialization z _ hp
  have k := (show Bracket r t z.V T from ⟨_,_,z.seq⟩).amp w
  refine ⟨_,_,_,?_,h.flatten (hx.anti ht),k,?_⟩
  · rw [len_tObj,hb,hz,mul_one]
  · rw [k.deg,len_tObj,hz,one_mul,hw]

end

abbrev Opens (f : Mor X Y) := SlopeLT 0 f.ker.obj

omit [Ready R] in
private theorem opens_of {g : Mor Y Z} {A : R.C} {k : Mor A Y}
    (hk : ExactA k g) (hm : k.Monic) (h : SlopeLT 0 A)
    {i : Mor X Y} (hi : i.Monic) : Opens (i ≫ₐ g) := by
  let f := i ≫ₐ g
  have h0 : (f.ker.incl ≫ₐ i) ≫ₐ g = 0 := by
    rw [Mor.seq_assoc]; exact f.exact_ker.seq_eq_zero
  refine h.sub (f := hk.lift hm _ h0) (Mor.Monic.of_seq (g := k) ?_)
  rw [ExactA.lift_seq]
  exact f.ker.incl_monic.seq hi

omit [Ready R] in
theorem Opens.pre {i : Mor X Y} {f : Mor Y Z} (h : Opens f) (hi : i.Monic) :
    Opens (i ≫ₐ f) :=
  opens_of f.exact_ker f.ker.incl_monic h hi

theorem Opens.pre_amp {f : Mor Y Z} (h : Opens f) (b : R.N)
    {i : Mor X (Y ⊗ₒ R.nObj b)} (hi : i.Monic) :
    Opens (i ≫ₐ (f ▷ₐ R.nObj b)) := by
  obtain ⟨e,m⟩ := (R.exact_right (R.nObj b)).leftExact f.exact_ker f.ker.incl_monic
  exact opens_of e m (SlopeLT.act R h _) hi

variable [PowerAPI] [TileAPI] [Map.SpecAPI] (r)

theorem micro [IsBundle X] {f : Mor X Y} (hf : Opens f) (hx : SlopeGE 0 X)
    (ht : 0 < t) {s δ : ℝ} (hs : 0 < s)
    (hx' : t * R.rk X ≤ δ / 4) (hy : R.call s Y ≤ δ / 4)
    (h : δ < R.deg X) :
    ∃ d, Gain r t f d ∧ δ / 2 / s * t ≤ d := by
  let u := R.trunc t X
  let g := u.incl ≫ₐ f
  refine ⟨_, (gain_one r ht.le g (R.trunc_ge t X)).after hx,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr ?_) ht.le⟩
  have h₁ : R.net t X ≤ R.net t u.obj := R.net_le_call ..
  have h₂ := R.net_le_call_of_monic s g.range.incl_monic
  have h₃ : R.net 0 g.ker.obj ≤ 0 := (hf.pre u.incl_monic).le.net_nonpos
  unfold net at h₁ h₂ h₃
  linarith only [R.deg_exact g.short_factor,hx',hy,h,h₁,h₂,h₃,
    mul_nonneg ht.le (R.rk_nonneg u.obj)]

end Matching
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Matching

private theorem cover_pair {C : Ac} [Abel C] (s : TorsionPair C)
    {A X Y Z : C} {i : Mor A X} {f : Mor X Y} {g : Mor X Z}
    (h : ShortExactA i f) (k : s.Cover (i ≫ₐ g)) :
    s.Cover (bip.lift f g) := by
  let j := i ≫ₐ g
  refine s.cover (i := j.ker.incl ≫ₐ i)
    ⟨j.ker.incl_monic.seq h.monic,?_,?_⟩ k.2
  · intro x
    rw [bip.lift_apply, bip.pair_eq_zero]
    constructor
    · rintro ⟨hx,hg⟩
      obtain ⟨a,rfl⟩ := (h.exact _).mp hx
      rw [← Mor.seq_apply] at hg
      obtain ⟨z,rfl⟩ := (j.exact_ker _).mp hg
      exact ⟨z,Mor.seq_apply ..⟩
    · rintro ⟨z,rfl⟩
      rw [Mor.seq_apply, ← Mor.seq_apply i g]
      exact ⟨h.exact.apply_eq_zero _, j.exact_ker.apply_eq_zero _⟩
  · intro b
    obtain ⟨x,hx⟩ := h.epic (bip.fst.act b)
    obtain ⟨a,ha⟩ := k.1 (bip.snd.act b - g x)
    refine ⟨i a + x, ?_⟩
    rw [Mor.seq_apply] at ha
    rw [bip.lift_apply, Mor.map_add,h.exact.apply_eq_zero,zero_add,hx,Mor.map_add,ha]
    simp

variable {R : Arith} [Ready R] {r : R.Radix} {t : ℝ} {X Y : R.C}

omit [Ready R] in
theorem Bracket.bip {a b : R.N} (h : Bracket r t a X) (k : Bracket r t b Y) :
    Bracket r t (bip a b) (bip X Y) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact bracket_of_short (h.bip k) (R.nObj.bipIso ..).symm ((r.slot _).bipIso ..).symm

variable (r)

private theorem gain_more {f : Mor X Y} (hx : SlopeGE 0 X)
    {a b : R.N} {T : R.C} (ht : Bracket r t a T) (hb : len R.N b = 1)
    {p : Mor (Y ⊗ₒ R.nObj b) T}
    {K : R.C} {i : Mor K (X ⊗ₒ R.nObj b)}
    (hs : ShortExactA i ((f ▷ₐ R.nObj b) ≫ₐ p))
    {d : ℝ} (h : Gain r t (i ≫ₐ (f ▷ₐ R.nObj b)) d) :
    Gain r t f (R.deg T + d) := by
  obtain ⟨c,v,S,hc,⟨q,hq⟩,hs',rfl⟩ := h
  refine ⟨b ⊗ₒ c,_,_,by rw [len_tObj,hb,hc,mul_one],
    Pass.flatten ?_ hx,(ht.amp c).bip hs',?_⟩
  · rw [wr_seq, Mor.seq_assoc] at hq
    refine ⟨bip.lift (p ▷ₐ R.nObj c) q, ?_⟩
    rw [bip.seq_lift, ← wr_seq]
    exact cover_pair _ (R.exact_right _ hs) hq
  · rw [R.deg_exact (bip.short_inl ..)]
    have e : R.deg (T ⊗ₒ R.nObj c) = _ := SlopeTilt.deg_act T c
    rw [e,hc,mul_one]

private theorem short_end {C : Ac} [Abel C] (X : C) :
    ShortExactA (aid X) (0 : Mor X 0) :=
  ⟨(Mor.IsIso.aid X).monic, fun x => ⟨fun _ => ⟨x, by simp⟩,fun _ => by simp⟩,
    fun z => ⟨0, by rw [(IsZeroA.zero _).all_eq_zero z]; simp⟩⟩

theorem gain_zero {f : Mor X Y} (hx : SlopeGE 0 X) : Gain r t f 0 := by
  refine ⟨tUnit _,0,0,len_tUnit _,⟨0,?_⟩,?_, R.deg_zero⟩
  · rw [Mor.seq_zero]
    exact R.signPair.cover (short_end _) (SlopeGE.act R hx _)
  · exact bracket_of_short (short_end 0)
      R.nObj.zeroIso.symm (r.slot t).zeroIso.symm

variable [PowerAPI] [TileAPI] [Map.SpecAPI]

private theorem loop [IsBundle X] {f : Mor X Y} (hf : Opens f) (hx : SlopeGE 0 X)
    (ht : 0 < t) {s δ : ℝ} (hs : 0 < s)
    (hx' : t * R.rk X ≤ δ / 4) (hy : R.call s Y ≤ δ / 4)
    (n : ℕ) (h : R.deg X ≤ δ + n * (δ / 2 / s * t)) :
    ∃ d, Gain r t f d ∧ R.deg X ≤ δ + d := by
  induction n generalizing X Y with
  | zero => exact ⟨0,gain_zero r hx, by simpa using h⟩
  | succ n ih =>
    rcases le_or_gt (R.deg X) δ with h₁|h₁
    · exact ⟨0,gain_zero r hx, by simpa⟩
    obtain ⟨_,⟨b,a,T,hb,⟨p,hp⟩,hk,rfl⟩,hg⟩ := micro r hf hx ht hs hx' hy h₁
    let g := (f ▷ₐ R.nObj b) ≫ₐ p
    have e : ShortExactA g.ker.incl g := ⟨g.ker.incl_monic,g.exact_ker,hp.1⟩
    have d : R.deg X = R.deg g.ker.obj + R.deg T := by
      have q : R.deg (X ⊗ₒ R.nObj b) = _ := SlopeTilt.deg_act X b
      rw [hb,mul_one] at q
      exact q.symm.trans (R.deg_exact e)
    obtain ⟨d',h',hd'⟩ := ih (hf.pre_amp b g.ker.incl_monic) hp.2
      (by
        apply le_trans _ hx'
        apply mul_le_mul_of_nonneg_left _ ht.le
        have q := R.rk_exact e
        rw [rk_tensor,rk_nObj,hb,mul_one] at q
        rw [q]
        exact le_add_of_nonneg_right (R.rk_nonneg T))
      (by rw [call_nObj,hb,mul_one]; exact hy)
      (by rw [Nat.cast_succ,d] at h; linarith only [h,hg])
    exact ⟨_,gain_more r hx hk hb e h', by linarith only [d,hd']⟩

open Filter

theorem loop_cover [IsBundle X] [IsBundle Y] {f : Mor X Y}
    (hf : Opens f) (hx : SlopeGE 0 X) {δ : ℝ} (hd : 0 < δ) :
    ∃ (t : ℝ) (m : ℕ), 0 < t ∧ ((m:ℝ)+1) * t = 1 ∧
      ∃ d, Gain r t f d ∧ R.deg X ≤ δ + d := by
  have hd' : 0 < δ / 4 := by positivity
  obtain ⟨s,hy,hs⟩ := (((Bundle.of Y).degree.tendsto_profit_atTop.eventually
    (ge_mem_nhds hd')).and (eventually_gt_atTop 0)).exists
  obtain ⟨m,hm⟩ := exists_nat_gt (R.rk X / (δ / 4))
  let t := ((m:ℝ)+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (R.deg X / (δ / 2 / s * t))
  refine ⟨t,m,ht,mul_inv_cancel₀ (by positivity),loop r hf hx ht hs ?_ ?_ n ?_⟩
  · refine (inv_mul_le_iff₀ (by positivity)).mpr ?_
    linarith only [(div_lt_iff₀ hd').mp hm,hd']
  · exact le_trans (Bundle.call_eq_profit (Bundle.of Y) s).le hy
  · exact ((div_lt_iff₀ (by positivity)).mp hn).le.trans (le_add_of_nonneg_left hd.le)

end Matching
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
