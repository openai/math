module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TranslateWind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Qual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Res


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6


set_option maxHeartbeats 30000

open Epoch WX Paint Time

namespace Phase.Ready

variable {C : Context} {I : Type} {u : I → ℝ} {P : Rail u}
variable {s t z : Finset ℝ} {hz : C.Zone z} {d : SplitZone s t z}
variable {x : ((hz.mono d.sub_left).wx u).Tray}
variable {y : ((hz.mono d.sub_right).wx u).Tray}
variable {a : (hz.wx u).Tray}

lemma extend_left {c : Crossing ((hz.mono d.sub_left).wx u)}
    {E : Crossing (hz.wx u)}
    {p : ((hz.mono d.sub_left).wx u).Depth}
    {g : (hz.wx u).Depth} {F : Flavor I}
    (h : Ready P c p F) (h₂ : Ready P E g F)
    (seam : c.step (d.limbL hz u).step = E)
    (fee : feeStep (d.limbL hz u).step p = g)
    (q : d.Stitch hz u x y a)
    (kx : Forced c x.w x.ps) (ka : Forced E a.w a.ps) :
    ((P.pair hz d).stack q).Rel ((P.pair hz d).stack q)
      (h.on q.left kx) (.id _) (h₂.on q.final ka) := by
  let q₀ : d.Stitch hz u ⟨x.w,[c.cut]⟩ ⟨y.w,[]⟩ ⟨a.w,[E.cut]⟩ :=
    { q with
      left_blank := c.blank q.left
      right_blank := WX.Tray.Solid.blank (((hz.mono d.sub_right).wx u).station.slotNil q.right)
      final_blank := E.blank q.final
      cuts k := by
        change k ∈ [E.cut] ↔ k ∈ [(d.limbL hz u).step.tm.cut c.cut] ∨ k ∈ []
        rw [Crossing.tm,seam,or_iff_left List.not_mem_nil] }
  have t := h.pair_left h₂ seam fee q₀ rfl rfl rfl
  rw [on_self,on_self] at t
  have r := (P.pair hz d).rel_descend _ t (ps := x.ps) (qs := y.ps) (rs := a.ps) q rfl
    ((P.paint (hz.mono d.sub_left)).restrict kx)
    (QSlot.killed_of_subset _ (List.nil_subset _)) ((P.paint hz).restrict ka)
  rw [Sat.descend_id] at r
  exact r

end Phase.Ready
end P6

namespace P4.WX.Paint.Pair

variable {C : Context} {W : WX C} {L M : W.Limb}
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {p : L.wx.Paint P} {q : M.wx.Paint Q} {r : W.Paint R} {K : BiAdd P Q R}
variable (h : Pair L M p q r K)
variable {x x' : L.wx.Tray} {y : M.wx.Tray} {z z' : W.Tray}
variable {w : Limb.QWeft L M (.clear _) x y z} {w' : Limb.QWeft L M (.clear _) x' y z'}

lemma rel_first {a c} {f : Sat x.slot x'.slot a} {l : Sat z.slot z'.slot c}
    (hr : w.stack.Rel w'.stack f (Sat.id _) l) :
    (h.stack w).Rel (h.stack w') (p.push f) (Sat.id _) (r.push l) := by
  have g := h.rel hr
  rw [q.push_id] at g
  exact g

end P4.WX.Paint.Pair

namespace P6.Translate

open Epoch Filter Time WX.Paint

set_option maxHeartbeats 30000

variable {X : Stage} {A B : Spot X}
variable (e : Passage A B) (S : Scenario X) (i : Bool)

namespace Passage

abbrev breeze : A.Duo B i :=
  (Trial.p.rail.paint X.zone).tent (Mer.ofSat _ (e.swirl Trial.b i))

abbrev lone : A.Solo B i := (e.move .spark i).raw

variable {i}

lemma breeze_match {d t d' t'} (g : A.Gate i d t) (g' : B.Gate i d' t')
    (h : (A.single i).Funded (B.single i) d t d' t') :
    Spot.Match (e.breeze i) (e.lone i) g g' := by
  let M := e.move Trial.b i
  exact ⟨_,(Trial.p.rail.paint X.starZone).push (M.top d t d' t'),
    (M.stencil g g' h (Trial.ok M.raw)).spell,
    _,(Trial.p.rail.paint X.zone).push (e.paid Trial.b i d t d' t'),
    (Trial.p.rail.pair X.zone X.split).rel_first (e.paid_rel h),
    ((Trial.p.rail.paint X.zone).tent_ofSat (e.paid Trial.b i d t d' t')).symm.trans
      (congrArg _ (e.paid_eq h))⟩


variable (i)

lemma breeze_model : S.Models (e.breeze i) (S.playMap (e.lone i)) := by
  apply Scenario.Models.pair
  filter_upwards [eventually_ge_atTop (B.single i).head] with d' hd'
  obtain ⟨d₀,H⟩ := ((e.move Trial.b i).leads (fun _ => e.live)).adequate d'
  filter_upwards [eventually_ge_atTop d₀,eventually_ge_atTop (A.single i).head] with d h hd
  filter_upwards [eventually_ge_atTop ((A.single i).override d)] with t ht
  obtain ⟨t₀,G⟩ := H t
  exact ⟨_, (A.single i).gate hd ht, (B.single i).gate hd' le_sup_right,
    e.breeze_match _ _ (G _ _ h le_sup_left)⟩

/-! ## Chime for a nontrivial crossing -/

variable (n : A.pivot ≠ B.pivot)

include e n in
lemma leaf : (A.root : ℝ) ∈ (B.single i).leaves :=
  Roster.fixed_leaf _ _ _ e.adm.le
    (fun h => n (congrArg X.left (Subtype.ext h)))

abbrev soloRay := (B.single false).ray (e.leaf false n)
abbrev jump := (e.soloRay n).step (X.inl Trial.b)

lemma jump_mem : (e.jump n).cut ∈ B.ribs Trial.b := by
  rw [jump, ← Crossing.tm, B.ribs_image _ false]
  exact List.mem_map_of_mem ((B.single false).ray_mem (e.leaf false n))

lemma forced (w) : Phase.Forced (e.jump n) w (B.cuts Trial.b) :=
  QSlot.killed_of_subset _ (by simpa using B.ribs_sub _ (e.jump_mem n))

lemma solar_zero (x) : (B.single i).solar x = .exp 0 :=
  Roster.solar_of_zero ((B.single i).lag_zero (fun _ => rfl))

lemma hasPing : ∃ z, Phase.Ready Trial.p.rail (e.soloRay n) z (.exp 0) := by
  rw [← solar_zero (B := B) false A.root]
  exact (Roster.solar_cost (e.leaf false n)).tune Trial.p (fun _ => rfl)

noncomputable def ping := (e.hasPing n).choose

lemma pinged : (B.single i).Tuned (e.leaf i n) Trial.p (e.ping n) (.exp 0) :=
  (e.hasPing n).choose_spec

lemma ping_step : Phase.Ready Trial.p.rail (e.jump n)
    (Phase.feeStep (X.inl Trial.b) (e.ping n)) (.exp 0) :=
  Phase.Ready.step (e.pinged false n) (X.inl Trial.b) Trial.p.rail.pass_id

abbrev lit : B.Duo B i :=
  (e.ping_step n).light (A := (B.atTag i).tray Trial.b) ((B.atTag i).valid _) (e.forced n _)

abbrev pulse (_e : Passage A B) (i : Bool) : B.Solo B i :=
  (X.epoch i).phase X.starZone none B.q B.star A.root

lemma pulse_echo :
    (B.single i).Echo (e.leaf i n) Trial.p (.exp 0)
      ((X.copyStar Trial.b).map (e.pulse i)) := by
  rw [← solar_zero (B := B) i A.root]
  exact (Roster.glow_reprise _ _ _ e.adm.le (e.leaf i n)).echo Trial.p

variable {i}

lemma lit_match {d t d' t'} (g : B.Gate i d t) (g' : B.Gate i d' t')
    (ht : t ≤ t') (hd : e.ping n ≤ (B.single i).room d d') :
    Spot.Match (e.lit i n) (e.pulse i) g g' := by
  exact ⟨_,Roster.note (e.pinged i n), (e.pulse_echo i n _ g g' ht hd).spell, _,_,
    Phase.Ready.extend_left (hz := X.zone) (d := X.split)
      (e.pinged i n) (e.ping_step n) rfl rfl
      ((B.atTag i).stitch Trial.b)
      ((B.single i).ray_forced _) (e.forced n _), rfl⟩

variable (i)

lemma lit_model : S.Models (e.lit i n) (S.playMap (e.pulse i)) := by
  apply Scenario.Models.pair
  filter_upwards [eventually_ge_atTop (B.single i).head] with d' hd'
  obtain ⟨d₀,m,r⟩ := (B.single i).room_more d' (e.ping n)
  filter_upwards [eventually_ge_atTop d₀] with d hd
  filter_upwards [eventually_ge_atTop ((B.single i).override d)] with t ht
  exact ⟨_,(B.single i).gate (hd'.trans (m.trans hd)) ht, (B.single i).gate hd' le_sup_right,
    e.lit_match n _ _ le_sup_left (r.trans (Roster.room_mono hd le_rfl))⟩

/-- The phase part when the roots agree is trivial. -/
def chime : B.Duo B i :=
  if n : A.pivot ≠ B.pivot then e.lit i n else .id _ _

/-- Model for the avatar switch. -/
def wind : A.Duo B i :=
  (e.breeze i).comp (e.chime i)

lemma wind_model : S.Models (e.wind i) (S.hop i A B e.adm.le) := by
  unfold wind chime
  split
  next n =>
    have k : S.hop i A B e.adm.le = S.playMap (e.lone i) ≫ S.playMap (e.pulse i) :=
      (congrArg (S.play i).map ((X.epoch i).pointMap_adm X.starZone none e.adm)).trans
        ((S.play i).map_comp _ _)
    rw [k]
    exact (e.breeze_model S i).comp (e.lit_model S i n)
  next n =>
    have k : S.hop i A B e.adm.le = S.playMap (e.lone i) :=
      congrArg (S.play i).map ((X.epoch i).pointMap_eq_pointRaw X.starZone none e.adm
        (congrArg (fun x : X.axes => (x : ℝ)) (not_not.mp n)))
    rw [k,Mer.comp_id]
    exact e.breeze_model S i

include e n in
lemma pivot_node : A.pivot ∈ (B.pose Trial.b).nodes := by
  rw [Spot.pose,NodePose.nodes_map]
  exact List.mem_map_of_mem
    (NodePose.mem_leaves _ _ |>.mp ((B.single false).lx_pose A.root (e.leaf false n)))

include e in
lemma pivot_watched : A.pivot ∈ Spot.Peep.watch B Trial.b := by
  by_cases h : A.pivot = B.pivot
  · rw [h]; exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e.pivot_node h))

end Passage

namespace Spot.Peep

variable (p : B.Peep Trial.b)

lemma cuts_sub : B.cuts Trial.b ⊆ p.stack :=
  fun _ => List.mem_cons_of_mem _

abbrev tray (C : Spot X) (i : Bool) : (X.W Trial.b).Tray :=
  ⟨(C.atTag i).score Trial.b,p.stack⟩

lemma window (C : Spot X) {x y} (hx : x ∈ watch B Trial.b) (hy : y ∈ watch B Trial.b) :
    Phase.Window (p.tray C i) x y :=
  ⟨p.blank v,p.marked v hx,p.marked v hy⟩
where v := (C.atTag i).valid Trial.b

end Spot.Peep

namespace Passage

variable (p : B.Peep Trial.b)

abbrev ring : Phase.Prism Trial.p.rail (p.tray B i) (p.tray B i) :=
  (e.chime i).descend (QSlot.killed_of_subset _ p.cuts_sub)
    (QSlot.killed_of_subset _ p.cuts_sub)

lemma bright (n : A.pivot ≠ B.pivot) : Phase.Bright (e.jump n) (p.tray B i) :=
  ⟨p.blank ((B.atTag i).valid _),
   (e.forced n _).trans (QSlot.killed_of_subset _ p.cuts_sub),
   p.marked ((B.atTag i).valid _) e.pivot_watched⟩

private lemma ring_ne (n : A.pivot ≠ B.pivot) :
    e.ring i p =
      (e.ping_step n).light (A := p.tray B i) ((B.atTag i).valid _) (e.bright i p n).forced := by
  unfold ring chime
  rw [dite_eq_left n]
  exact (e.ping_step n).descend_light (A := (B.atTag i).tray Trial.b)
    ((B.atTag i).valid _) (e.forced n _) (e.bright i p n).forced (QSlot.killed_of_subset _ p.cuts_sub)

lemma refracts :
    Phase.Refracts A.pivot B.pivot (e.ring false p) (e.ring true p) := by
  by_cases n : A.pivot ≠ B.pivot
  · rw [e.ring_ne false p n,e.ring_ne true p n]
    exact (e.ping_step n).refracts (e.ping_step n) (e.bright false p n) (e.bright true p n)
  · unfold ring chime
    rw [dite_eq_right n,dite_eq_right n,Mer.descend_id,Mer.descend_id,not_not.mp n]
    exact Phase.Refracts.id (p.blank ((B.atTag true).valid _))
      (p.marked ((B.atTag true).valid _) List.mem_cons_self)

end Passage
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
