module

public import OAI.NumberTheory.Langlands.AddEnv.Atlas
public import OAI.NumberTheory.Langlands.AddEnv.Stamp
import OAI.NumberTheory.Langlands.AFExact

/-! # Cut degrees on charted bundles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

namespace Atlas

variable {G : Ac.{0}} [Abel G] {P : ProtoAdd G} {W : World G} {S : Atlas P W}
variable {X Y : W.C} {A B : G}

namespace Charts
variable {e : IsoA (W.η X) A} {x : P.Sym A} (c : S.Charts e x)
include c

lemma bound (U : Sb (W.η X)) : W.d X U ≤ P.d x (e.hom.push U) := by
  refine iSup₂_le fun V h => ?_
  subst U
  obtain ⟨z,cz⟩ := S.charts (S.basic.bundle_sub c.bundle V) (.refl _)
  have i : P.Intg z x (W.η.map V.incl ≫ₐ e.hom) := cz.intg c (f := V.incl) (by
    simp [AF.Carries])
  rw [cz.degree, P.coe_deg, AF.sub, ← Mor.range_seq]
  exact i.total_le_range ((S.exact.map_monic V.incl_monic).seq e.hom_monic)

lemma attain (U : Sb (W.η X)) (h : P.d x (e.hom.push U) ≠ ⊥) :
    ∃ V : Sb X, W.η.sub V = U ∧ P.d x (e.hom.push U) = W.degree V.obj := by
  obtain ⟨y,f,m,r⟩ := ProtoAdd.Saturated.sub S.res.saturated (P.obj x) _ h
  obtain ⟨k,hk⟩ := (S.charts_i y).lift c (P.intg f)
  have mono : (W.η.map k).Monic :=
    ((show (W.η.map k ≫ₐ e.hom).Monic from by
      rw [hk.comm]; exact (S.genIso _).hom_monic.seq m.monic)).of_seq
  refine ⟨k.range, e.hom_monic.push_injective ?_, ?_⟩
  · rw [S.exact.sub_range, ← Mor.range_seq, hk.comm, Mor.range_seq,
      (S.genIso _).hom_epic.range, Mor.push_top, r]
  · rw [S.basic.degree_range (S.basic.monic (S.bundle_i _) mono), S.degree_i, ← r]
    exact m.range

lemma d (U : Sb (W.η X)) : W.d X U = P.d x (e.hom.push U) := by
  refine le_antisymm (c.bound _) ?_
  by_cases h : P.d x (e.hom.push U) = ⊥
  · rw [h]
    exact bot_le
  obtain ⟨V,rfl,v⟩ := c.attain U h
  rw [v]
  exact World.bound V

end Charts

lemma coherent [Measured G] [LengthComplete G] (r : Regular P) (S : Atlas P W) :
    W.Coherent where
  toBasic := S.basic
  torsion := S.tors_max
  cover X := by
    obtain ⟨x,p,h⟩ := S.res.resolves.cover X
    exact ⟨_, S.bundle_i x, p,h⟩
  complete := inferInstance
  bounded X h := by
    obtain ⟨x,c⟩ := S.charts h (.refl _)
    obtain ⟨t,k⟩ := r.bdd x
    exact ⟨t,fun _ => (c.bound _).trans (k _)⟩
  usc X h U t lt := by
    obtain ⟨x,c⟩ := S.charts h (.refl _)
    simp only [c.d, IsoA.refl_hom, Mor.aid_push] at lt ⊢
    obtain ⟨ε,e,w⟩ := Metric.eventually_nhds_iff.mp (r.usc _ _ _ lt)
    exact ⟨ε,e,fun V k => w (by rwa [dist_comm, Sb.dist_eq])⟩
  saturation X h U u := by
    obtain ⟨x,c⟩ := S.charts h (.refl _)
    obtain ⟨V,v,d⟩ := c.attain U ((c.d U).symm.trans_ne u)
    rw [← c.d] at d
    exact ⟨V, (S.basic.saturated_iff v).mpr d,d⟩

/-- Chart a full subobject through the ambient frame. -/
def Slice (S : Atlas P W) (e : IsoA (W.η X) A) (U : Sb X) (x : P.Sym A) : Prop :=
  ∃ (Z : W.C) (j : Mor Z X) (d : IsoA (W.η Z) A),
    j.range = U ∧ S.Charts d x ∧ W.η.Carries d e j (aid _)

namespace Slice
variable {e : IsoA (W.η X) A} {U : Sb X} {x : P.Sym A}

private lemma iso {Z : W.C} {j : Mor Z X} {d : IsoA (W.η Z) A}
    (h : W.η.Carries d e j (aid _)) : (W.η.map j).IsIso := by
  have : W.η.map j = (d.trans e.symm).hom := e.hom_monic.cancel.mp (by rw [h.comm]; simp)
  rw [this]
  exact IsoA.hom_isIso _

lemma full (s : S.Slice e U x) : W.η.sub U = ⊤ := by
  obtain ⟨Z,j,d,rfl,c,h⟩ := s
  rw [S.exact.sub_range, (iso h).epic.range]

lemma degree (s : S.Slice e U x) : W.degree U.obj = P.deg x := by
  obtain ⟨Z,j,d,rfl,c,h⟩ := s
  rw [S.basic.degree_range (S.basic.monic c.bundle (iso h).monic)]
  exact c.degree

lemma intg (s : S.Slice e U x) {y} (a : S.Charts e y) : P.Intg x y (aid _) := by
  obtain ⟨Z,j,d,rfl,c,h⟩ := s
  exact c.intg a h

lemma push_le (s : S.Slice e U x) {d : IsoA (W.η Y) B} {V : Sb Y} {y : P.Sym B}
    (t : S.Slice d V y) (b : W.Bundle Y)
    {f : Mor X Y} {g : Mor A B} (h : W.η.Carries e d f g) :
    f.push U ≤ V ↔ P.Intg x y g := by
  obtain ⟨_,i,m,rfl,ci,hi⟩ := s
  obtain ⟨_,j,n,rfl,cj,hj⟩ := t
  rw [← Mor.range_seq]
  have k := hi.seq h
  rw [Mor.aid_seq] at k
  constructor
  · intro le
    obtain ⟨u,r⟩ := (S.basic.monic cj.bundle (iso hj).monic).exists_lift _ le
    rw [← r] at k
    apply ci.intg cj (f := u)
    have w := k.comm
    rwa [W.η.map_seq, Mor.seq_assoc, hj.comm, Mor.seq_aid] at w
  · intro integral
    obtain ⟨u,r⟩ := ci.lift cj integral
    have eq : i ≫ₐ f = u ≫ₐ j := S.basic.faithful_into b (d.hom_monic.cancel.mp (by
      rw [k.comm, (r.seq hj).comm, Mor.seq_aid]))
    rw [eq]
    exact Mor.range_seq_le ..

lemma le_iff (s : S.Slice e U x) {V y} (t : S.Slice e V y) (b : W.Bundle X) :
    U ≤ V ↔ P.Intg x y (aid _) := by
  simpa using s.push_le t b (W.η.carries_aid e)

lemma unique (s : S.Slice e U x) {V} (t : S.Slice e V x) (b : W.Bundle X) : U = V :=
  le_antisymm ((s.le_iff t b).mpr (P.intg_aid _)) ((t.le_iff s b).mpr (P.intg_aid _))

lemma change_sym (s : S.Slice e U x) {y} (h : P.Respects x y (.refl _)) : S.Slice e U y := by
  obtain ⟨_,i,m,r,c,k⟩ := s
  exact ⟨_,i,m,r,c.change_sym h,k⟩

lemma some_slice {y} (c : S.Charts e y) (h : P.Intg x y (aid _)) : ∃ U, S.Slice e U x :=
  let ⟨i,k⟩ := (S.charts_i (P.obj x)).lift c h
  ⟨_,_,i,_,rfl,S.charts_i _,k⟩

lemma some_symbol (S : Atlas P W) (e : IsoA (W.η X) A)
    (b : W.Bundle X) (full : W.η.sub U = ⊤) : ∃ x, S.Slice e U x := by
  have i : (W.η.map U.incl).IsIso :=
    (S.exact.map_monic U.incl_monic).isIso (Mor.epic_iff_range.mpr full)
  obtain ⟨x,c⟩ := S.charts (S.basic.bundle_sub b U) (i.iso.trans e)
  refine ⟨x,_,U.incl,_,U.range_incl,c,?_⟩
  exact (Mor.seq_aid _).symm


/-- A full subobject contains the saturation iff the cut still has
full degree there. -/
lemma contains (s : S.Slice e U x) {V : Sb (W.η X)} {T : Sb X}
    (sat : W.Saturation V T) :
    T ≤ U ↔ P.d x (e.hom.push V) = W.d X V := by
  obtain ⟨Z,i,d,rfl,c,h⟩ := s
  have m := S.basic.monic c.bundle (iso h).monic
  have p : W.Saturation ((W.η.map i).pull V) (i.pull T) :=
    ⟨by rw [S.exact.sub_pull, sat.1], fun Q u =>
      Mor.push_le_iff.mp (sat.2 _ (by rw [S.exact.sub_push, u, (iso h).epic.push_pull]))⟩
  have coord : d.hom.push ((W.η.map i).pull V) = e.hom.push V := by
    have r := h.comm
    rw [Mor.seq_aid] at r
    rw [← r, Mor.seq_push, (iso h).epic.push_pull]
  rw [← coord, ← c.d, (S.basic.saturated_iff p.1).mp p,
    (S.basic.saturated_iff sat.1).mp sat, EReal.coe_eq_coe_iff,
    ← S.basic.degree_push_monic m]
  rcases (Mor.push_le_iff.mpr (le_refl (i.pull T))).lt_or_eq with l|r
  · have g := S.basic.degree_lt l (by
      rw [S.exact.sub_push, S.exact.sub_pull, (iso h).epic.push_pull])
    exact iff_of_false (fun k => l.ne (by rw [Mor.push_pull, inf_eq_left.mpr k])) g.ne
  · exact iff_of_true (r.symm.trans_le (Mor.push_le_range ..)) (by rw [r])

end Slice
end Atlas
end OAI.NumberTheory.Langlands.AddEnv
