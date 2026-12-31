module

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
public import OAI.NumberTheory.Langlands.UFrame.BlendNat
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Display reindexing naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B

variable {J : Type} {W : UFrame J} [U.CI] [W.CI]
variable [ExtensionKit.{0,0}] {Lid : Slide S a}

namespace Slide

variable {r : W.Reindex U}

local notation "Lo" => Lid.rig U
local notation "H" => Lid.rig W
local notation "ground" => r.brook (fun _ => B)
local notation "air" => r.brook (fun _ => a.g.brew fun _ => B)
local notation "water" => r.brook (fun _ => Sea)
local notation "rise" => Lid.incl r

namespace ReindexOk

variable (hr : Lid.ReindexOk r) {d : ℝ} {X Y : (Lid.rig U).actor.N}
include hr

lemma ambient_arr (f : Mor ((Lo).actor.W.eval d X) ((Lo).actor.W.eval d Y)) :
    (H).ambient.arr ((rise).arr f) = (air).arr ((Lo).ambient.arr f) := by
  have hu := ((rise).rel_arr f).then_spree ((H).ambient.rel_arr _)
  have hv := ((Lo).ambient.rel_arr f).then_spree ((air).rel_arr _)
  apply hu.unique
  rw [Spree.Rel, Spree.seq_sp, Emb.spree_sp, Emb.spree_sp, hr.ambient]
  exact hv

lemma ambient_mat (f : (Lo).actor.W.Mat X Y) :
    (H).ambient.mat ((rise).mat f) = (air).mat ((Lo).ambient.mat f) := by
  apply Wires.coeff_ext
  intro d
  simpa only [Emb.arr_coeff] using hr.ambient_arr ((Lo).actor.W.coeff f d)

lemma ep_rel (z : a.Ends I)
    {f : Mor ((Lo).actor.W.eval d X) ((Lo).actor.W.eval d Y)}
    {g} (hf : ((Lo).ep z).Rel d f g) :
    ((H).ep (fun j => z (r j))).Rel d ((rise).arr f) ((ground).arr (X := X) (Y := Y) g) := by
  apply (((rise).rel_arr f).then_iff (t := (H).ep _)).mp
  rw [Spree.Rel, Spree.seq_sp, Emb.spree_sp, hr.ep]
  exact hf.then_spree ((ground).rel_arr g)

lemma slot_rel {K} (s : Shot S a U K)
    {f : Mor ((Lo).actor.W.eval d X) ((Lo).actor.W.eval d Y)}
    {g} (hf : ((Lo).slot s).Rel d f g) :
    ((H).slot (s.reindex r)).Rel d ((rise).arr f) ((water).arr (X := s.F X) (Y := s.F Y) g) := by
  apply (((rise).rel_arr f).then_iff (t := (H).slot (s.reindex r))).mp
  rw [Spree.Rel, Spree.seq_sp, Emb.spree_sp, hr.slot]
  exact hf.then_spree ((water).rel_arr g)

end ReindexOk

variable [B.Central] {P : Pod B D}

omit [Serre.Available.{0}] [Brew] [Blend] in
private lemma mat_inj {Q T : Cloud} (e : Emb Q T) {X Y : Q.N} :
    Function.Injective (e.mat (X := X) (Y := Y)) := by
  intro f g he
  apply Wires.coeff_ext
  intro d
  apply e.arr_injective
  rw [Emb.arr_coeff, Emb.arr_coeff, he]

namespace Valid

variable (h : Lid.Valid P) (r)
include h

lemma incl_central : (rise).Central := by
  intro t X
  apply mat_inj (H).ambient
  rw [(h.reindex r).ambient_mat, (h.holds U).ambient_central,
    (h.holds W).ambient_central, r.brook_central]
  rfl

lemma incl_move (m : I → B.S.Move) :
    (rise).Move (U.bmove _ m) (W.bmove _ (fun j => m (r j))) := by
  intro X Y f
  apply mat_inj (H).ambient
  rw [(h.reindex r).ambient_mat, (h.holds U).ambient_move, (h.holds W).ambient_move,
    r.brook_move, (h.reindex r).ambient_mat]

lemma incl_carries (t : I → B.S.Region) :
    (rise).Carries (U.cls t) (W.cls fun j => t (r j)) := by
  choose m n hm using fun i => B.S.exists_twins (t i)
  exact ⟨_, _, _, _, (U.twins_store_of_forall _ hm).agree,
    W.twins_store_of_forall _ (fun j => hm (r j)), h.incl_move r m, h.incl_move r n⟩

lemma static_mat {X Y} (f : (Low).W.Mat X Y) :
    (rise).mat ((Lo).static.mat f) = (H).static.mat ((ground).mat f) := by
  apply mat_inj (H).ambient
  rw [(h.reindex r).ambient_mat, (h.holds U).ambient_static, (h.holds W).ambient_static]
  exact r.brook_tint B a.g f

lemma static_arr {d X Y} (f : Mor ((Low).W.eval d X) ((Low).W.eval d Y)) :
    (rise).arr ((Lo).static.arr f) = (H).static.arr ((ground).arr f) := by
  obtain ⟨g, rfl⟩ := (Low).W.lift f
  rw [Emb.arr_coeff, Emb.arr_coeff, Emb.arr_coeff, Emb.arr_coeff, h.static_mat]

lemma static_sub {d X} (p : Sb ((Low).W.eval d X)) :
    (rise).sub ((Lo).static.sub p) = (H).static.sub ((ground).sub p) := by
  obtain ⟨_, f, rfl⟩ := (Low).W.X_range_surj p
  rw [Emb.sub_range, Emb.sub_range, Emb.sub_range, Emb.sub_range, h.static_arr]

lemma incl_id {X Y} (f : (Lo).actor.W.Mat X Y) : (Lid.incl (.id U)).mat f = f := by
  apply mat_inj (Lo).ambient
  rw [(h.reindex _).ambient_mat, UFrame.Reindex.brook_id]
  rfl

lemma incl_comp {N : Type} {G : UFrame N} [G.CI] (t : G.Reindex W)
    {X Y} (f : (Lo).actor.W.Mat X Y) :
    (Lid.incl (r.comp t)).mat f = (Lid.incl t).mat ((rise).mat f) := by
  apply mat_inj (Lid.rig G).ambient
  rw [(h.reindex _).ambient_mat, (h.reindex _).ambient_mat, (h.reindex _).ambient_mat]
  exact r.brook_comp _ t _

lemma acts_incl {X Y} (f : Script B D U X Y) (hf : ∀ i, P.Poly (f i))
    {x} (hx : (Lo).Acts f x) :
    (H).Acts (X := (ground).F X) (Y := (ground).F Y) (fun j => f (r j)) ((rise).mat x) := by
  obtain ⟨y, hy⟩ := (h.holds W).acts (X := (ground).F X) (Y := (ground).F Y)
    (fun j => f (r j)) (fun j => hf _)
  have he : (rise).mat x = y := by
    apply mat_inj (H).ambient
    rw [(h.reindex r).ambient_mat, hx.realize, hy.realize, Script.ambient]
    exact r.brook_bmat _ ((U.tint B a.g).F X) ((U.tint B a.g).F Y) _
  rw [he]
  exact hy

end Valid
end Slide
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
