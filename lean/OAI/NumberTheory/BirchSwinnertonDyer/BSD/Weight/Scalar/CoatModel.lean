module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Chern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Coat

/-!
# Models for covers

Over QP over the valuation ring with connected generic fiber, every coat
(connected cover on the generic fiber with ℓ-group monodromy, ℓ ≠ p)
extends. Moreover,
the good compactification property for open curves propagates through
such covers. The step in the induction is a cyclic cover from taking
roots of a section. We choose potential branching according to residue.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar


open QP hiding B

variable {ℓ : ℕ}

section Cut

variable {R : Type} [CommRing R] {X U : QP R}

structure Bright (c : Cut X.space) (j : U ⟶ X) : Prop where
  ok : (c.pull j.hom).s.Everywhere

variable {c : Cut X.space} {j : U ⟶ X}

lemma Bright.one (j : U ⟶ X) : Bright 1 j :=
  ⟨fun _ => Cut.one_good _⟩

def frameSec {L : LineBundle X.space} (j : U ⟶ X)
    (s : (L.pull j.hom).Section) (h : s.Everywhere) : U ⟶ X.frames L :=
  ⟨((X.vectorCut L).basic.lift (X.vectorLift L j s).hom (fun x => h x)) ≫
    (X.framesIso L).inv.hom⟩

def stamp (h : Bright c j) : U ⟶ X.frames c.L :=
  frameSec j (c.pull j.hom).s h.ok

lemma stamp_sq (h : Bright c j) :
    stamp h ≫ X.framesIncl c.L = j ≫ X.vectorSect c.L c.s := rfl

lemma stamp_proj (h : Bright c j) : stamp h ≫ X.framesProj c.L = j := rfl

lemma stamp_one (j : U ⟶ X) :
    stamp (Bright.one j) = j ≫ stamp (Bright.one (𝟙 X)) := rfl

lemma Bright.bc {S : Type} [CommRing S] (h : Bright c j) (g : R →+* S) :
    Bright (c.bc g) (j.bc g) := ⟨fun x => h.ok x⟩

end Cut

namespace Pur

variable (p : Pur ℓ)

section

variable {X U : QP K} {L : LineBundle X.space} {c : Cut X.space} {j : U ⟶ X}
variable {ψ : Hm U ℓ}

/-- Expressible, up to scalar, as a tone along the section. -/
def Printed (h : Bright c j) (ψ : Hm U ℓ) : Prop :=
  ∃ (a : Hm (X.frames c.L) ℓ) (r : ZMod ℓ), p.Tone a ∧ ψ = r • pb (stamp h) a

variable {p} in
lemma Tone.adjust {a : Hm (X.frames L) ℓ} (ha : p.Tone a)
    {b : Hm X ℓ} (db : (Hm X ℓ).Deg 1 b) :
    p.Tone (pb (X.framesProj L) b + a) := by
  refine ⟨((pb _).deg₀ db).add ha.deg, ?_⟩
  rw [map_add, ha.res, add_eq_right]
  exact (p.pb_res_exact _ _ _).mpr ⟨pb (X.vectorProj L) b,(pb_comp ..).symm⟩

lemma print_one (j : U ⟶ X) {b : Hm X ℓ} (db : (Hm X ℓ).Deg 1 b) :
    p.Printed (Bright.one j) (pb j b) := by
  obtain ⟨a,ha⟩ := p.has_tone (L := (1 : Cut X.space).L) (p.one_ch X)
  refine ⟨_,1,ha.adjust (db.sub ((pb (stamp (Bright.one (𝟙 X)))).deg₀ ha.deg)), ?_⟩
  rw [one_smul,map_add, ← pb_comp,stamp_proj, map_sub, stamp_one j,pb_comp j, sub_add_cancel]

variable {Y : QP K} {i : Y ⟶ X}

lemma print_res_one (H : Bright c j) (sq : Cut.CutBy c.single i.hom)
    (d : ClosedCodim i 1) (w : Complement i j)
    (dψ : (Hm U ℓ).Deg 1 ψ) (r : p.res d w ψ = un Y ℓ) :
    p.Printed H ψ := by
  obtain ⟨a,ha⟩ := p.has_tone (L := c.L) (by
    rw [p.cut_ch c sq d]
    exact (p.res_gy_exact d w _).mpr ⟨ψ,r⟩)
  obtain ⟨b,db,k⟩ := (pb j).lift_deg (dψ.sub ((pb (stamp H)).deg₀ ha.deg))
    ((p.pb_res_exact d w _).mp (by
      rw [map_sub,r,← p.pb_res (X.vectorZero_codim _) (X.frames_complement _) _ _
        (cut_sq c sq) (stamp_sq H),ha.res,pb_un,sub_self]))
  exact ⟨_,1,ha.adjust db, by
    rw [one_smul,map_add, ← pb_comp,stamp_proj,k,sub_add_cancel]⟩

lemma print_cases [ConnectedSpace (pts Y)] [Fact ℓ.Prime]
    (H : Bright c j) (sq : Cut.CutBy c.single i.hom)
    (d : ClosedCodim i 1) (w : Complement i j)
    (dψ : (Hm U ℓ).Deg 1 ψ) :
    p.Printed H ψ ∨ p.Printed (Bright.one j) ψ := by
  obtain ⟨z,r⟩ := degree_zero ((p.res d w).deg dψ)
  by_cases hz : z = 0
  · rw [hz,zero_smul] at r
    obtain ⟨b,db,rfl⟩ := (pb j).lift_deg dψ ((p.pb_res_exact d w _).mp r)
    exact .inr (p.print_one _ db)
  · obtain ⟨a,q,ha,e⟩ := p.print_res_one H sq d w (dψ.smul (z⁻¹))
      (by rw [ZMod.map_smul,r,inv_smul_smul₀ hz])
    exact .inl ⟨a,z*q,ha,by rw [mul_smul,← e,smul_inv_smul₀ hz]⟩

end

end Pur

/-- For Kummer cover étale on U, stamp morphism on that cover factors through
the frame power. -/
lemma through {X U : QP K} {j : U ⟶ X} (D : Kummer X.space ℓ)
    (h : (D.pull j.hom).Clear) :
    ∃ r, h.map ≫ stamp (c := D.cut) (j := j) ⟨h.good⟩ =
      r ≫ radicalFrames X D.rad := by
  let w := frameSec (L := D.rad.line) (h.map ≫ j) (D.pull j.hom).sectionY
    ((D.pull j.hom).sectionY_frame h.pos h.good)
  refine ⟨w,QP.hom_ext (Sch.hom_ext fun _ y => ?_)⟩
  refine congrArg (LineBundle.TotalRaw.mk _) (LineMod.Frame.ext ?_)
  rw [← Radical.vec_val]
  exact ((D.pull j.hom).solution y).symm

variable {f : Fr} {U V X : QP f.R}

/-- Candidate for tracking a character. We defer connectedness until the
degree check. -/
structure Dims (ψ : Hm (U.bc f.gen) ℓ) (q : V ⟶ U) : Prop where
  cover : q.hom.IsEtCover
  num (x) : Nat.card ((q.bc f.gen).hom.app cx ⁻¹' {x}) = ℓ
  zero : pb (q.bc f.gen) ψ = 0

namespace Pur

variable [Fact ℓ.Prime] {ψ : Hm (U.bc f.gen) ℓ}

lemma printed_model (ne : ℓ ≠ f.p) [ConnectedSpace (pts (X.bc f.gen))]
    {c : Cut X.space} {j : U ⟶ X} (h : Bright c j)
    {p : Pur ℓ} (t : p.Printed (h.bc f.gen) ψ) :
    ∃ (D : Kummer X.space ℓ) (g : (D.pull j.hom).Clear),
      D.cut = c ∧ Dims ψ g.map := by
  obtain ⟨a,r,ha,k⟩ := t
  obtain ⟨e,he⟩ := ha.full
  obtain ⟨N,hN⟩ := unit_radical_model (Z := X) (M := c.L) (approximation f) ha.deg e he
  let D : Kummer X.space ℓ := ⟨c,N⟩
  have g : (D.pull j.hom).Clear := ⟨NeZero.pos ℓ,f.isUnit_of_ne_p ℓ ne,h.ok⟩
  refine ⟨D,g,rfl,⟨g.finite,g.etale⟩,fun x => g.card x, ?_⟩
  obtain ⟨w,hw⟩ := through (X := X.bc f.gen) (j := j.bc f.gen) (D.bc f.gen) (g.bc f.gen)
  have H : g.map.bc f.gen ≫ stamp (h.bc f.gen) =
      w ≫ radicalFrames (X.bc f.gen) (N.bc f.gen) := hw
  rw [k,pb_smul,← pb_comp,H,pb_comp]
  erw [hN,map_zero,smul_zero]

variable [ConnectedSpace (pts (U.bc f.gen))]

variable (p : Pur ℓ)
include p

lemma any_model (ne : ℓ ≠ f.p) (dψ : (Hm _ _).Deg 1 ψ) :
    ∃ (V : QP f.R) (q : V ⟶ U), Dims ψ q := by
  have t := p.print_one (𝟙 _) dψ
  rw [pb_id] at t
  obtain ⟨D,g,-,s⟩ := printed_model (ψ := ψ) ne (p := p) (Bright.one (𝟙 U)) t
  exact ⟨_,_,s⟩

lemma hole_model (ne : ℓ ≠ f.p) (dψ : (Hm _ _).Deg 1 ψ)
    (j : U ⟶ X) [IsOpenImmersion j.hom.scheme.left] {x}
    (dim : X.Dim 1) (holes : Holes j {x}) :
    ∃ (V : QP f.R) (q : V ⟶ U), Dims ψ q ∧ Compactifies f.gen f.red j.hom q.hom := by
  have conn := (conn_iff _).mpr (holes.conn dim ((conn_iff _).mp inferInstance))
  suffices ∃ (c : Cut X.space) (h : Punch j x c),
      p.Printed ((show Bright c j from ⟨h.away⟩).bc f.gen) ψ by
    obtain ⟨c,h,t⟩ := this
    obtain ⟨D,g,rfl,s⟩ := printed_model ne ⟨h.away⟩ t
    exact ⟨_,_,s,D.compactifies g.pos g.unit dim holes h⟩
  let w := holes.complement
  let d := mark_codim dim x
  obtain ⟨c,r,sq⟩ := zero_cut d
  have punch := Punch.of_cut r sq w
  have : ConnectedSpace (pts ((trivial f.R).bc f.gen)) := by
    have : Unique (pts ((trivial f.R).bc f.gen)) := inferInstanceAs (Unique Unit)
    infer_instance
  rcases p.print_cases ((show Bright c j from ⟨punch.away⟩).bc f.gen)
      (sq.bc f.gen) (d.bc f.gen) (w.bc f.gen) dψ with t|t
  · exact ⟨c,punch,t⟩
  · exact ⟨1,Punch.one,t⟩

end Pur

lemma conn_iso {Y Z : QP K} (e : Y ≅ Z) (h : ConnectedSpace (pts Z)) :
    ConnectedSpace (pts Y) :=
  (Sch.isoPt ((QP.toSch K).mapIso e.symm) cx).surjective.connectedSpace
    (e.inv.hom.continuous_app cx)

variable [Fact ℓ.Prime]

section Turn

variable {Y Z : QP K} [ConnectedSpace (pts Y)] {w : Z ⟶ Y} {ψ : Hm Y ℓ}

lemma identify (t : Turn w ψ) (e : U.bc f.gen ≅ Y) {q : V ⟶ U}
    (h : Dims (pb e.hom ψ) q) :
    ∃ i : V.bc f.gen ≅ Z, i.hom ≫ w ≫ e.inv = q.bc f.gen := by
  let v := q.bc f.gen ≫ e.hom
  have r : Tracks v ψ := by
    have := conn_iso e inferInstance
    obtain ⟨x⟩ : Nonempty (pts (U.bc f.gen)) := inferInstance
    have b : PB (𝟙 _) (q.bc f.gen) v e.hom :=
      Sch.PtPullback.of (.of_horiz_isIso ⟨rfl⟩)
    refine track_of_pull ((h.cover.bc f.gen).comp (.of_isIso _)) (e.hom.hom.app cx x) ℓ ?_
      ((square_card b x).symm.trans (h.num x)) ((pb_comp ..).trans h.zero)
    rw [loopHom_index_of_surjective _ _ (t.surjective _)]
    simp
  have := r.connected
  obtain ⟨x⟩ : Nonempty (pts (V.bc f.gen)) := inferInstance
  have := t.tracks.connected
  have := cover_surj t.tracks.cover
  obtain ⟨z,hz⟩ := Sch.surjective_app_ac w.hom cx (v.hom.app cx x)
  obtain ⟨i,hi,-⟩ := track_iso r t.tracks hz.symm
  exact ⟨i, by rw [← Category.assoc,hi]; simp [v]⟩

lemma Pur.turn_model (p : Pur ℓ) (ne : ℓ ≠ f.p)
    (t : Turn w ψ) (e : U.bc f.gen ≅ Y) :
    HasModel (w ≫ e.inv) := by
  have := conn_iso e inferInstance
  have d := (pb e.hom).deg₀ t.deg
  obtain ⟨V,q,h⟩ := p.any_model ne d
  obtain ⟨i,hi⟩ := identify t e h
  obtain ⟨fin,et⟩ := h.cover
  refine ⟨V,q,i,fin,et,hi,lands_mk ((conn_iff _).mp (conn_iso i t.tracks.connected)) ?_⟩
  intro X j _ x dim holes
  obtain ⟨W,r,k,c⟩ := p.hole_model ne d j dim holes
  obtain ⟨b,hb⟩ := identify t e k
  refine ⟨W,r,i ≪≫ b.symm,k.cover.finite,?_,c⟩
  rw [← hb, ← hi]
  simp

end Turn

/-- Every coat extends; the extension can be compactified whenever
the base can as an open curve. -/
theorem Pur.coat_model (p : Pur ℓ) (ne : ℓ ≠ f.p)
    [ConnectedSpace (pts (U.bc f.gen))] {Y : QP K} {v : Y ⟶ U.bc f.gen}
    (h : IsCoat ℓ v) : HasModel v := by
  refine h.induct (fun a => HasModel a) (fun v _ => HasModel.iso v) ?_
  rintro Y Z v r ⟨V,q,e,_,_,he,g⟩ w ψ t
  have := r.connected
  obtain ⟨W,m,i,_,_,hi,k⟩ := p.turn_model ne t e
  obtain ⟨fin,et⟩ := map_comp m q
  refine ⟨W,m ≫ q,i,fin,et,?_,k.comp g⟩
  change _ = m.bc f.gen ≫ q.bc f.gen
  rw [← hi, ← he]
  simp

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
