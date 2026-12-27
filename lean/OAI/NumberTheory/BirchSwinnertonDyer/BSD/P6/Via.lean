module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Porter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Splice.Drop

/-!
# The static transporter, and successive extension

Exterior comparison respects adding two spectator zones in succession,
as is proved by descending nested pins on a common sufficiently deep
square.
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 BSD.Bound Log Epoch

namespace PCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {W : C} {I : Type*} {b c : PBase W I}
variable {p : I → End W} {X Y : PCat b}

lemma static_eqTo (e : X = Y) : (eqToHom e).Static := by cases e; exact static_id

lemma cut_eqTo (e : X = Y) (d : PLevel b.u) :
    (eqToHom e).cut d d = eqToHom (congrArg (·.cut d) e) := by
  cases e
  exact X.cutπ_self d

lemma Hom.Static.extend {f : X ⟶ Y} (hf : f.Static) (h : b.CanExtend c p) :
    ((extend h).map f).Static := by
  apply PMatrix.ext; intro i r j
  rw [extend_mat]
  nth_rw 1 [hf]
  change _ = Formal.const ((f.mat i r j * Formal.constRingHom W (p i)) 0)
  simp
  exact (map_mul (Formal.constRingHom W) _ _).symm

end PCat

namespace Exterior

variable {I : Type} {u : I → ℝ} {e : Epoch}
variable {s t z : Finset ℝ}

section
variable {C : Context} (hz : C.Zone z) (D : SplitZone s t z) (u : I → ℝ)
variable (n : I → Docking)

private lemma posePeel :
    WX.Limb.PeelTray (D.limbL hz u) (D.limbR hz u)
      ((D.zoneL hz).wx u).unitTray ((D.zoneR hz).wx u).unitTray (hz.wx u).unitTray :=
  ⟨⟨D.apart hz u,rfl,rfl⟩, .refl []⟩

private abbrev poseMatch : Match D
    (poseStamp (D.zoneL hz) u n) (poseStamp (D.zoneR hz) u n) (poseStamp hz u n) where
  w := (posePeel hz D u).qWeft (WX.blank_unit ..) (WX.blank_unit ..) (WX.blank_unit ..)
  eq := D.tm_anchor hz u _

private lemma poseMatch_hom :
    (poseMatch hz D u n).iso.hom = (D.vacJoin hz u n).unit.hom :=
  congrArg Iso.hom (hz.product_pose D u n (poseMatch hz D u n).w)

end

namespace Splice

variable {hs : e.Zone s} {ht : e.Zone t} {hz : e.Zone z}
variable {k l n : I → Docking}
variable {p p' p'' : I → End e.R.W.arch}
variable {X : e.Roster hs (Bgt.basic u) k} {Y : e.Roster ht (Bgt.basic u) l}
variable {Z : e.Roster hz (Bgt.basic u) n}
variable (g : Splice X Y p) (j : Splice Y Z p') (k' : Splice X Z p'')

lemma join_ext :
    j.extend.obj g.extY = k'.extY :=
  congrArg (fun F => F.obj X.y)
    (g.toGrows.extend_trans u j.toGrows k'.toGrows)

abbrev both := SplitZone.chain g.sub j.sub

include j
lemma also : g.Allows g.diff n :=
  fun i _ hx => (j.agreeDock i (g.diff.sub_right hx)).symm

variable {d h : Rise u} (x : X.Gate d h) (y : Y.Gate d h) (z' : Z.Gate d h)

private lemma corner_assoc {m} (hm : Finset.Nonempty m) :
    (hz.exactTensor j.diff u).map ((g.also j).corner x y hm).hom (𝟙 _) ≫
        ((j.allows j.diff).corner y z' hm).hom =
      ((hz.exactAssoc g.diff (g.both j) j.diff k'.diff u).app _ _ _).hom ≫
      (hz.exactTensor k'.diff u).map (𝟙 _)
        ((g.both j).vacJoin (k'.diff.zoneR hz) u n).unit.hom ≫
      ((k'.allows k'.diff).corner x z' hm).hom := by
  let E := poseMatch (k'.diff.zoneR hz) (g.both j) u n
  rw [← poseMatch_hom]

  exact Match.iso_assoc
    ((g.also j).printBadge x y hm) E
    ((j.allows j.diff).printBadge y z' hm)
    ((k'.allows k'.diff).printBadge x z' hm)
    (fun i a b c => eq_of_heq <|
      (j.pair j.diff i _ c).trans <| (g.pair g.diff i a b).trans (k'.pair k'.diff i a _).symm)

include x y z' in
lemma cut_chain :
    ((j.extend.map g.pass.hom) ≫ j.pass.hom).cut d d =
      (eqToHom (g.join_ext j k') ≫ k'.pass.hom).cut d d := by
  let v := g.also j
  let w := j.allows j.diff
  let r := k'.allows k'.diff
  rw [PCat.cut_comp _ _ (j.respects _ (j.deep y z')),
      PCat.cut_comp _ _ (k'.respects _ (k'.deep x z')), PCat.cut_eqTo]
  exact (v.pins_pass x y).trans
    (hz.exactAssoc g.diff (g.both j) j.diff k'.diff u)
    (w.pins_pass y z') (r.pins_pass x z') (g.corner_assoc j k' x y z' _)
    (v.adds.unit_trans w.adds ((g.both j).vacJoin _ u n) r.adds X.y d)
    (w.adds.unit_natural g.pass.hom d d)


lemma chain :
    j.extend.map g.pass.hom ≫ j.pass.hom =
      eqToHom (g.join_ext j k') ≫ k'.pass.hom := by
  apply PCat.Hom.Static.ext_cut
    ((g.static.extend _).comp j.static)
    ((PCat.static_eqTo _).comp k'.static)
  obtain ⟨a,ha⟩ := g.head_bound
  obtain ⟨b,hb⟩ := j.head_bound
  intro m
  let m' := max m ⌈max a b⌉₊
  refine ⟨m',m',le_max_left ..,le_max_left ..,?_⟩
  let d := Rise.const u m'
  have hc : max a b ≤ (m' : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have dg : g.head ≤ d :=
    fun i => (Nat.cast_le (α := ℝ)).mp ((ha i).trans ((le_max_left ..).trans hc))
  have dj : j.head ≤ d :=
    fun i => (Nat.cast_le (α := ℝ)).mp ((hb i).trans ((le_max_right ..).trans hc))
  obtain ⟨h,x,y⟩ := g.gate dg
  obtain ⟨h',_,z'⟩ := j.gate dj
  exact g.cut_chain j k' (h := h ⊔ h')
    (x.rise le_sup_left) (y.rise le_sup_left) (z'.rise le_sup_right)

end Splice
end Exterior
end BSD.P6

namespace BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Exterior

variable (e : Epoch)

namespace Make

variable {I : Type} {u : I → ℝ}
variable {s z : Finset ℝ} {k l : I → Docking}
variable {q r : ℝ → ℝ} {p : I → End e.R.W.arch}

/-- Splice at any fixed stellar mask admitted on the smaller zone. -/
lemma splice (hk : (Bgt.basic u).Orb k) (hl : (Bgt.basic u).Orb l)
    (g : e.Grows s k q z l r p) (A : Short s) :
    Splice (Roster.fixed e g.source hk (q A.val.root) A)
      (Roster.fixed e g.zone hl (r A.val.root) (g.lift A)) p where
  sub := g.sub
  zone := g.zone
  agreeDock := g.agreeDock
  agreeCut := fun _ _ => rfl
  p_eq := g.p_eq
  root := rfl
  face := rfl
  masks := rfl
  prices := funext (fun _ => g.agreeCut (A.face_subset A.val.root_mem))

abbrev splicePt {k l : Docking} {p}
    (g : e.Widen s k q z l r p) (A : Short s) :=
  splice e (Bgt.orb_const Bgt.spark k) (Bgt.orb_const Bgt.spark l) g A



noncomputable def serve : Porter e where
  port g A := (splicePt e g A).pass
  trans g h j A :=
    (splicePt e g A).chain (splicePt e h _) (splicePt e j _)
  bound hk hl g A :=
    PCat.HasIso.of_iso (splice e hk hl g A).pass
      (splice e hk hl g A).forward (splice e hk hl g A).inverse_forward (fun _ => rfl)

/-- Kernel seal, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessVia`. -/
noncomputable opaque porterSeal :
    {x : Porter e // x = Make.serve e} :=
  ⟨_, rfl⟩

end Make
end BSD.P6.Epoch

end OAI.NumberTheory.BirchSwinnertonDyer
