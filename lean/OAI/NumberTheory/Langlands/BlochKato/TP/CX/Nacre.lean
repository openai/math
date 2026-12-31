module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Copper
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Gear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CXLaunch

/-!
# Launching from a guided fleet
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric Studio.Fabric.Op MUL Pixel Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable {a b : HP I K}
variable {D ι : Type} [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]
variable {q : ℕ} [Fact q.Prime] {r : Rotor K q (D × ι)}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem buoy (h : ClearRay a) : ∃ c : Buoy I K, c.pole = a := by
  let f n i := (reps a n i).2 ⊔ 0
  have ae : ∀ᶠ n in uf.f, ∀ i, reps a n i = Pole.anchor (f n i) := by
    filter_upwards [h.free,(draw_zero.le (draw a)).mp h.nonneg] with n hf hn i
    exact Prod.ext (hf i) (sup_eq_left.mpr (hn i).2).symm
  have qp : RowQP (fun n i => Anchor.width (f n i)) := by
    apply (draw a).width.qp.congr
    filter_upwards [ae] with n hn i
    rw [hn]
    simp
  let c : Buoy I K := ⟨f,fun _ _ => le_sup_right, qp⟩
  exact ⟨c, ((draw a).eq c.draw_pole).mpr ae |>.symm⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype D] [Fintype ι] in
private theorem receives (v : K) (c : Duo I K)
    (n : North r c.a.pole) (s : South r v c.b.pole) :
    c.Receives r v := by
  refine ⟨fun _ i => lightTime i, ?_⟩
  filter_upwards [n.lit,s.lit,c.a.draw_pole.eventually,c.b.draw_pole.eventually]
    with _ left right el er
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨_,t⟩ := left i
    apply t.ray
    rw [el]; exact (c.a.tag_pos c.u _ i j).ne'
  · rintro ⟨i,j⟩
    obtain ⟨_,t⟩ := right i
    apply t.ray
    rw [er]; exact (c.b.tag_pos c.u _ i j).ne'

variable {p : Panel K} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {x y : ℕ} {G : HS I K} {d t : HD I K}
variable {X : Hull E I K}
variable {m : Mask X.F} {g : Fleet X.F} {w : Wallet X.F}
variable {coef : Aqp I →+* X.F.Op X.F ∅ 0}
variable {l : LieQuotient K}

private abbrev dial (w : Wallet X.F) (coef : Aqp I →+* X.F.Op X.F ∅ 0) : Dial X.F :=
  ⟨w, coef.comp (Aqp.const _)⟩

local notation "M" => g.roll r
local notation "se" => (seam x y G : HD I K)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem collapse {s : Set (HD I K)}
    (co : X.F.Covers {se} s) (nn : 0 ≤ t)
    (f : X.F.Op X.F {se} t) (u : X.F.Op X.F s 0)
    (eq : f.cut (layer se s) = (u.cut (Set.subset_insert se s)).pay nn) :
    u.pay nn = f.restrict co := by
  have both : X.F.Covers (insert se s) s := by
    apply Roll.cover_all
    rintro z (rfl|hz)
    · exact co
    exact X.F.covers_subset (Set.singleton_subset_iff.mpr hz)
  have e := congrArg (Op.restrict · both) eq
  rw [Op.cut,Op.cut,restrict_restrict,restrict_pay,restrict_restrict,restrict_refl] at e
  exact e.symm

section
variable (pays : m.Pays coef) (copper : m.Copper p w coef) (guide : m.Guides l S g)
    (use : p.Use X.F) (glyph : GlyphAPI K)
    (ok : r.Sound) (less : r.Lesser l) (ev : Envoy S x y G t)

include pays copper guide use glyph ok less ev

private theorem close (v : K) (north : North r a) (south : South r v b)
    (grip : HGrip G a b) (pd : Pocket p d)
    (active : (p.bed I).w d x = HP.width a) (pass : (p.bed I).w d y = HP.width b) :
    (dial (X := X) w coef).Close ((M).move x y G t) (r.U v) {mark y b, mark x a} d := by
  obtain ⟨aa,rfl⟩ := buoy north.toClearRay
  obtain ⟨bb,rfl⟩ := buoy south.toClearRay
  obtain ⟨mesh,eval⟩ := ((eventually_all.mpr fun j => eventually_all.mpr fun k =>
    (guide (glyph.letter ok less j k) ev).eval)).exists
  let c : Duo I K := ⟨x,y,aa,bb,mesh,ev.ne⟩
  obtain ⟨norm,loss⟩ := copper.loss r v c ok (receives _ _ north south) pd active pass
  have co : X.F.Covers {se} c.cuts :=
    .singleton (use.grip ev.ne ev.nonneg ev.short aa.pole_nonneg bb.pole_nonneg grip)
  have zen : Zenith p d := ⟨pd.rect,pd.high⟩
  have read : Bijective (X.F.castH c.cuts d) :=
    zen.twin use ev.ne.symm bb.pole_nonneg aa.pole_nonneg pass active
  rw [Set.pair_comm, show {mark x aa.pole, mark y bb.pole} = c.cuts from rfl]
  refine ⟨co,ev.fee_nonneg,X.F.selfRead (m.map c norm) d, fun j k => ?_⟩
  obtain ⟨z,hz,tiny⟩ := loss j k
  refine ⟨m.map c z, collapse (X := X) co _ _ _
    (eval j k c rfl rfl rfl (.grip grip) z hz _ _), ?_⟩
  let val := r.U v j k
  have eq : m.map c (Aqp.const _ val) = (coef (Aqp.const _ val)).cut (Set.empty_subset _) :=
    pays c (Aqp.const _ val)
  have cf : X.F.selfRead ((dial (X := X) w coef).vl val) d =
      selfReadRing read (m.map c (Aqp.const _ val)) := by
    rw [← selfRead_eq,eq,selfRead_cut (use.loom.pos.castEmpty _) read]
    rfl
  rw [cf,selfRead_eq read,selfRead_eq read]
  rw [selfRead_eq read,map_sub,map_sub] at tiny
  constructor
  · rwa [← map_mul, ← map_mul,mul_comm z]
  · rwa [← map_mul, ← map_mul]

end

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem big (glide : (M).Glides (Envoy S))
    (ev : Envoy S x y G t) (twice : Envoy S x y (G+G) t) (s j k) :
    Dial.Big s ((M).move x y G t j k) := by
  unfold Dial.Big
  rw [← map_add]
  have le : G ≤ G+G := le_add_of_nonneg_right ev.nonneg
  have cut := Roll.cover_smaller X.F x y le ev.nonneg
  have c := glide.smaller twice ev le cut le_rfl le_rfl
  rw [mpay_refl,mpay_refl] at c
  have e := Matrix.ext_iff.mpr c j k
  have cover : X.F.Covers (insert (seam x y (G+G)) s) (insert se s) := by
    apply Roll.cover_all
    rintro _ (rfl|hm)
    · exact cut.trans (X.F.covers_subset (layer ..))
    exact X.F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ hm))
  refine ⟨cover, ((M).move x y (G+G) t j k).cut (layer _ s),?_⟩
  rw [← e,Roll.moveAt,mrestrict_apply,Op.cut,Op.cut,restrict_restrict,restrict_restrict]

/-- Launch the standard rack from wallet bounds and gear readings. -/
theorem Singing.launch {U P : Hull E I K} {dock : Dock U P X}
    {mp : Roll P.F (D × ι)} {wind : Wind ι}
    (sing : Singing p S dock mp (M) wind)
    (panel : p.OK) (out : ∀ v, Place.infinite v ∈ S) (long : LongBlocks π)
    (glide : (M).Glides (Envoy S)) (glyph : GlyphAPI K)
    (valid : w.Valid p)
    (pays : m.Pays coef) (copper : m.Copper p w coef) (guide : m.Guides l S g)
    (ok : r.Sound) (less : r.Lesser l) (awake : r.Awake) :
    Launch p S π dock mp (M) wind := by
  refine ⟨sing,panel,out,long,glide,?_⟩
  intro x y G ne sample
  have use := sing.nat.xUse
  have ev : Envoy S x y G (mark x (HP.stamp S HB.cubeFee)) :=
    (sample.pencil π).envoy ne cube_payment
  refine ⟨q, inferInstance, r, l, dial (X := X) w coef, use,
    ⟨valid,use.loom.pos,copper.constant⟩, ok, less, awake, ne, HP.stamp_isPin _ HB.cubeFee_nonneg,
    sample, big glide ev ((sample.pencil π).envoy_double ne cube_payment), ?_⟩
  intro v a b d n s
  exact close pays copper guide use glyph ok less ev v n s (n.grip s sample.filled)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
