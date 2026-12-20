module
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map
public import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Base
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost

/-!
# Packets and dyadic grids are protected in renewal
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut
open Translation Cube


section
variable {W : Coh} [W.Coords] {P : GoodSet} {F : W.C.RF}

theorem radIso (f : F.IsRF P) {B : Box} {p : Nat.Primes} {u v : ℝ}
    (hp : p ∈ P) (hu : u ≤ v) : (W.η.arr ((F.slot B).rad p u v)).Iso :=
  (f.sharp B hp hu).generic

theorem radEq {E : Curve} {σ : W.RFPacket E} {a : ℝ}
    (f : F.IsRF P) (r : F.IsRFPacket P a σ)
    (B : Box) {p : Nat.Primes} {u v : ℝ} (hp : p ∈ P) (hu : u ≤ v) (g b) :
    (W.η.arr ((F.slot B).rad p u v)).map (σ B u g b) = σ B v g b := by
  let m := W.η.arr ((F.slot B).rad p u v)
  have k := r.fan B v
  have w : IsFan ⊥ (W.η.ob (F.S B v)).full a (fun x y => m.map (σ B u x y)) :=
    (r.fan B u).map
      ((radIso f hp hu).scaleOn
        (W.η.arr_on ((f.valid.slot B).rad ..))).toLatMapOn (fun _ _ => rfl)
  have rank : IsStrictOn ⊥ (W.η.ob (F.S B v)).full OAI.NumberTheory.HeckeWeil.AR.len :=
    IsStrictOn.ofLen bot_le
  apply rank.eq_of_le (w.mem g b) (k.mem ..) (r.map_rad ..)
  exact (sub_right_inj.mp ((k.rank_clip rank.toIsValOn g b).trans
    (w.rank_clip rank.toIsValOn g b).symm)).le

end

variable {T : Tower} [T.Bridge] {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] [EvalTheory] {G : QGroup}
  {i : W.Strong D} [i.Coords] {Q : Tests T W.N} {R : Rotation (W.evalBase P) G}
  {K : ℝ} {n : ℕ} {M : Mix T D n} {j : Fin n} {o : Renew.Output W D P G T}
  {d : ℕ} {v : PhaseV T W P G} {V : Vertical T D}
  {Q' : Tests T D.N} {s : PhaseV T D P G}
  (h : Stock i Q R K M j o (d := d) v V Q' s)
include h

/-- Relate a cut on an old slot and a cut on the corresponding construction
in the model. -/
structure Pair (A : HMat ℕ) (B : Box) (X : ℝ → W.G.Cut) (Y : ℝ → D.G.Cut) : Prop where
  stable : (v.phase A).Stable B X
  eq (w) : Y w = send h (X w)

variable {A : HMat ℕ} (ha : A.DP (Y d)) {B : Box}
include ha

theorem bottom : Pair h A B (fun _ => ⊥) (fun _ => ⊥) where
  stable := {
    reg := fun _ => ((h.before.ready ha).isRF.bundle_S ..).reg_bot
    map_eq := fun {_} _ {_ _} _ => Arr.map_bot _
    mask := fun _ {_} _ => (Arr.map_bot _).le }
  eq _ := by rw [send, i.g.cut_bot, bot_mul_cut]

theorem allPair :
    Pair h A B (fun w => (v.q.gS A B w).full) (fun w => ((model h).gS A B w).full) where
  stable := {
    reg := fun _ => ((h.before.ready ha).isRF.bundle_S ..).reg_full
    map_eq := by
      intro p hp u z huz
      have f := (h.before.ready ha).isRF
      have r := radIso f (B := B) hp huz
      have t := W.η.arr_on ((f.valid.slot B).rad p u z)
      erw [map_full t.src, r.epi.im, t.tgt]
      rfl
    mask := fun w {m} _ => by
      have t := (v.phase A).proj_on B w m
      exact (map_le_full _ _).trans (le_of_eq (congrArg Ob.full t.tgt)) }
  eq w := by
    rw [← match_obj h ha]
    have e := (protect h ha).obj B w
    rw [add_zero] at e
    erw [e, send, i.g.cut_fullT, full_mul]
    rfl


section
variable {X Y} {Z L} (x : Pair h A B X Y) (z : Pair h A B Z L)
include x z

theorem meet : Pair h A B (fun w => X w ⊓ Z w) (fun w => Y w ⊓ L w) where
  stable := {
    reg := fun w => (x.stable.reg w).inf (z.stable.reg w)
    map_eq := fun {_} hp {_ _} hu => by
      rw [(radIso (h.before.ready ha).isRF hp hu).mono.map_inf, x.stable.map_eq hp hu,
        z.stable.map_eq hp hu]
    mask := fun w {_} hm => le_inf
      ((map_mono _ inf_le_left).trans (x.stable.mask w hm))
      ((map_mono _ inf_le_right).trans (z.stable.mask w hm)) }
  eq w := by
    rw [x.eq, z.eq]
    have u := x.stable.reg w
    have u' := z.stable.reg w
    unfold send
    rwₒ [Map.cut_inf _ _ u.le u'.le,
      inf_mul_cut (X := i.g.ob (W.η.ob (((v.phase A).fam.slot B).obj w))) _ _ le_rfl]

omit ha in
theorem join : Pair h A B (fun w => X w ⊔ Z w) (fun w => Y w ⊔ L w) where
  stable := {
    reg := fun w => (x.stable.reg w).sup (z.stable.reg w)
    map_eq := fun {_} hp {_ _} hu => by rw [map_sup, x.stable.map_eq hp hu, z.stable.map_eq hp hu]
    mask := fun w {_} hm => by rw [map_sup]; exact sup_le_sup (x.stable.mask w hm) (z.stable.mask w hm) }
  eq w := by
    rw [x.eq, z.eq]
    unfold send
    rw [Map.cut_sup,sup_mul_cut]

end


section
variable {ι : Type*} {X : ℝ → ι → W.G.Cut} {Z : ℝ → ι → D.G.Cut}
    (xz : ∀ j, Pair h A B (fun w => X w j) (fun w => Z w j))
include xz

theorem meets (t : Finset ι) :
    Pair h A B
      (fun w => fmeet (v.q.gS A B w).full t (X w))
      (fun w => fmeet ((model h).gS A B w).full t (Z w)) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using allPair h ha (B := B)
  | @insert k t _ ih =>
    simp only [fmeet_insert]
    exact meet h ha (xz k) ih

theorem joins (t : Finset ι) :
    Pair h A B (fun w => fjoin ⊥ t (X w)) (fun w => fjoin ⊥ t (Z w)) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using bottom h ha (B := B)
  | @insert k t _ ih =>
    simp only [fjoin_insert]
    exact join h (xz k) ih

end

variable [RFTransport] [PacketRF.Pricing]

theorem packet {k} (hk : k ∈ Y d) (g b) :
    Pair h A B
      (fun w => v.q.axes A k B w g b)
      (fun w => (model h).axes A k B w g b) where
  stable := {
    reg := fun w => h.before.full.packet_reg ha.wallPD.valid (.axis hk) B w g b
    map_eq := fun {_} hp {_ _} hu => radEq (h.before.ready ha).isRF
      (h.before.full.packet ha.wallPD.valid ha.pd (.axis hk)) B hp hu g b
    mask := fun w {_} hm => h.before.proj_packet ha B w hm hk g b }
  eq _ := model_axes_send h ..


public theorem packet_price {k} (hk : k ∈ Y d) (w g b) :
    D.Reg ((Vertical.base v o A).S B w) ((model h).axes A k B w g b) ∧
    D.qdeg ((Vertical.base v o A).S B w) ((model h).axes A k B w g b) ≤
      W.qdeg (v.q.S A B w) (v.q.axes A k B w g b) := by
  have p := packet h ha hk g b (B := B)
  rw [p.eq w]
  exact transfer h ha p.stable w

theorem dyad {I} (hI : I ⊆ Y d) (n S) :
    Pair h A B
      (fun w => v.q.dyad A B w I n S)
      (fun w => (model h).dyad A B w I n S) := by
  unfold PacketRF.dyad PacketGrid.ker kerSet
  apply meets h ha
  intro f
  unfold PacketGrid.cell cellKer
  apply joins h ha
  intro k
  exact packet h ha (hI k.2) _ _

omit ha in
public theorem ok_model [W.TorComplete] [PacketRF.RetrofitTheory] [PacketRF.Transport] :
    Model (model h) s.q d K (Vertical.base v o) o.J where
  eq := ⟨spectator h, rfl, rfl⟩
  full := full h
  retro := {
    rf := baseRF h
    eta := match_obj h
    res := match_res h
    shorten := fun ha => shorten h ha
    dyad := by
      intro a I n ha hI hn B S
      have t := h.before.full.retrofit.dyad ha hI hn B S
      have k := dyad h ha hI n S (B := B)
      rw [k.eq B.mass, base_r h ha]
      have u := transfer h ha k.stable B.mass
      exact ⟨u.1,u.2.trans t.le⟩ }

end OAI.NumberTheory.BSD.RADCOM.C13.Opening
