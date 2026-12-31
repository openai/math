module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.DialCyl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Above

/-!
# Making the passive day from the dial
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] {k : Sky s G H}
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}
    {O : Orchestra σ G H} {p : s.Score O.motif} {d : ℝ} {ζ : Tie G H}

/-- Parameters in building the day, including an absolute graph identification. -/
structure Phase (k : Sky s G H) (g : Console M P G) (d t : ℝ)
    (p : s.Score O.motif) (ζ : Tie G H) where
  D : s.Dial P t
  ok : Dial.Works k g d ζ D
  hd : 0 < d
  hdt : d < t
  orchestra : O.Laws ζ
  cover : p.Covered ζ k
  graph {X Y : K} (f : O.Arrow X Y) (b : ℝ) :
    k.w.cut b (G.F.graphSb (O.ink f)) =
      (s.road b).graphSb (s.D.W.coeff (p.fixed f) b)
  free : ∃ U : Filter (Key H), U.NeBot ∧
    ∀ {X Y : K} (f : G.arr X Y), ∀ᶠ l in U, Key.Passive g (Key.start ζ l f)

namespace Phase

variable (r : Phase k g d t p ζ)

abbrev big := r.D.rail.T t
abbrev small := r.D.rail.T d
abbrev union := r.D.x.couple k g t d
abbrev gate := r.D.x.extend d t
abbrev gateAt (X) := s.D.R.active.wl (s.root X) r.gate
abbrev pool := r.D.rail.L

structure Sun (X Y : K) (f : s.Ray X Y)
    (u : s.SunRay r.big X Y) (v : s.SunRay r.small X Y) : Prop where
  low : ∃ c, Key.Passive g (O.ink c) ∧ p.fixed c = f
  high : Above k u
  coupled : r.union.Ray (s.D.W.coeff f t) (s.D.W.coeff u t)
  square : r.gateAt X ≫ₐ u = v ≫ₐ r.gateAt Y

@[instance_reducible] def day : s.Day t where
  big := r.big
  small := r.small
  inc := r.gate
  Sun := r.Sun
  Tied _ := r.union.Rel

include r
theorem ht : 0 < t := r.hd.trans r.hdt

theorem ht' : t ≤ t + 2*d := by linarith [r.hd]

theorem hd' : d ≤ t + 2*d := r.hdt.le.trans r.ht'

theorem atBig : t ∈ Set.Icc 0 (t + 2*d) := ⟨r.ht.le,r.ht'⟩

theorem atSmall : d ∈ Set.Icc 0 (t + 2*d) := ⟨r.hd.le,r.hd'⟩

theorem runs : r.D.x.Runs k g t d :=
  r.ok.runs r.ht r.ht' ⟨r.hd.le,r.hdt.le⟩

theorem func : Coupling.Functional r.union :=
  Pocket.Runs.functional r.runs

theorem floor : k.floor.Laws H.stored := r.cover.laws.floor

theorem opened : Above k r.gate :=
  (r.ok.horizontal r.atSmall).seq r.floor (Above.wire r.floor _)

theorem silent : s.D.R.stored.Supports ⊥ r.gate :=
  (r.ok.x.place_empty r.atSmall).seq (by intro; simp)

theorem returns :
    ∃ m, Above k m ∧ s.D.R.stored.Supports ⊥ m ∧ r.gate ≫ₐ m = aid _ := by
  obtain ⟨q,hq⟩ := r.ok.x.extend_split r.ok.rail r.hd.le r.hdt.le r.ht'
  exact ⟨_,Above.wire r.floor q,by intro; simp,hq⟩

theorem splitAt (X : K) :
    ∃ m, Above k m ∧ s.D.R.stored.Supports ⊥ m ∧ r.gateAt X ≫ₐ m = aid _ := by
  obtain ⟨q,hq,hq',e⟩ := r.returns
  refine ⟨_,hq.wl r.floor (s.root X),hq'.wl _,?_⟩
  rw [gateAt, ← Active.wl_seq,e, Active.wl_aid]

section
omit [Serre.Available] [Brew] [Wires.ExtensionKit] r
variable (p)

theorem fixed_map (f : Mor X Y) :
    p.fixed (O.ob.map f) = s.D.W.wire.map (s.root.map f) :=
  p.map (s.root.map f)

theorem fixed_seq (c : O.Arrow X Y) (b : O.Arrow Y Z) :
    p.fixed (c ≫ₐ b) = p.fixed c ≫ₐ p.fixed b :=
  p.seq (s.root X) (s.root Y) (s.root Z) (fun _ => c) fun _ => b

theorem fixed_wr (c : O.Arrow X Y) (Z : K) :
    p.fixed (O.active.wr c Z) = s.D.R.active.wr (p.fixed c) (s.root Z) :=
  p.wr (s.root X) (s.root Y) (fun _ => c) (s.root Z)

theorem fixed_wl (c : O.Arrow X Y) (Z : K) :
    p.fixed (O.active.wl Z c) = s.D.R.active.wl (s.root Z) (p.fixed c) := by
  rw [Active.wl,fixed_seq,fixed_seq,fixed_map,fixed_map,fixed_wr]
  rfl
end

theorem ink_wl (c : O.Arrow X Y) (Z : K) :
    O.ink (O.active.wl Z c) = G.A.wl Z (O.ink c) := by
  rw [Active.wl,r.orchestra.seq,r.orchestra.seq,r.orchestra.map,r.orchestra.map,
    r.orchestra.wr]; rfl

theorem fixed_high (f : H.arr X Y) : p.fixed (O.ho f) = k.floor.fixed f :=
  (r.cover.fixed (s.root X) (s.root Y) (fun _ => f)).symm

theorem wire (f : Mor X Y) :
    r.Sun X Y (s.D.W.wire.map (s.root.map f))
      (s.D.W.wire.map (s.root.map f ▷ₐ r.big))
      (s.D.W.wire.map (s.root.map f ▷ₐ r.small)) where
  low := ⟨_,by rw [r.orchestra.map]; exact Key.passive_wire _ _,fixed_map p f⟩
  high := Above.wire r.floor _
  coupled := by
    rw [Wires.coeff_wire,Wires.coeff_wire]
    exact r.union.wire f
  square := s.D.R.active.wl_natural _ _

variable {r}
variable {f : s.Ray X Y} {u : s.SunRay r.big X Y} {v : s.SunRay r.small X Y}

namespace Sun

variable (h : r.Sun X Y f u v)

include h

theorem seq {a b c} (h' : r.Sun Y Z a b c) :
    r.Sun X Z (f ≫ₐ a) (u ≫ₐ b) (v ≫ₐ c) where
  low := by
    obtain ⟨e,he,rfl⟩ := h.low
    obtain ⟨e',he',rfl⟩ := h'.low
    exact ⟨_,by rw [r.orchestra.seq]; exact he.seq he',fixed_seq p e e'⟩
  high := h.high.seq r.floor h'.high
  coupled := by
    rw [Wires.coeff_seq,Wires.coeff_seq]
    exact r.union.seq h.coupled h'.coupled
  square := by rw [← Mor.seq_assoc,h.square,Mor.seq_assoc,h'.square,Mor.seq_assoc]

theorem add {a b c} (h' : r.Sun X Y a b c) :
    r.Sun X Y (f + a) (u + b) (v + c) where
  low := by
    obtain ⟨e,he,rfl⟩ := h.low
    obtain ⟨e',he',rfl⟩ := h'.low
    exact ⟨e+e',by rw [r.orchestra.add]; exact he.add he',
      p.add (s.root X) (s.root Y) (fun _ => e) (fun _ => e')⟩
  high := h.high.add r.floor h'.high
  coupled := by
    rw [Wires.coeff_add,Wires.coeff_add]
    exact r.union.add h.coupled h'.coupled
  square := by rw [Mor.seq_add,Mor.add_seq,h.square,h'.square]

theorem paper :
    ∃ z : P.pred (bip X Y),
      (∀ b, bare k g b z = (s.road b).graphSb (s.D.W.coeff f b)) ∧
      r.D.x.projected t z = (s.reel t r.big).graphSb (s.D.W.coeff u t) := by
  obtain ⟨e,⟨z,hz⟩,rfl⟩ := h.low
  have he (b) : bare k g b z = (s.road b).graphSb (s.D.W.coeff (p.fixed e) b) := by
    rw [bare, ← hz,r.graph]
  have cc := r.D.x.couple_cut k g t d z
  rw [he t] at cc
  exact ⟨z,he,r.func cc h.coupled⟩

theorem left (Z : K) :
    r.Sun (Z ⊗ₒ X) (Z ⊗ₒ Y) (s.D.R.active.wl (s.root Z) f)
      (s.extendRay Z u) (s.extendRay Z v) where
  low := by
    obtain ⟨e,he,rfl⟩ := h.low
    exact ⟨_,by rw [r.ink_wl]; exact he.left Z,fixed_wl p e Z⟩
  high := (Above.wire r.floor _).seq r.floor
    ((h.high.wl r.floor _).seq r.floor (Above.wire r.floor _))
  coupled := by
    obtain ⟨_,hz,hu⟩ := h.paper
    exact Pocket.couple_ray_left (r.ok.cyl r.ht) d (hz t) hu Z
  square := extendRay_square _ Z h.square

theorem down : Above k v := by
  obtain ⟨q,hq,-,hq'⟩ := r.splitAt Y
  have : (r.gateAt X ≫ₐ u) ≫ₐ q = v := by
    rw [h.square,Mor.seq_assoc,hq',Mor.seq_aid]
  rw [← this]
  exact ((r.opened.wl r.floor _).seq r.floor h.high).seq r.floor hq

theorem quiet_big : s.D.R.stored.Supports ⊥ u := by
  obtain ⟨z,-,hu⟩ := h.paper
  refine h.high.quiet_graph (s.railF r.big) r.floor r.ht ?_
  exact show s.D.R.SupportsSb ⊥ ((s.reel t r.big).graphSb _) from
    hu ▸ (r.ok.quiet z)

theorem quiet_small : s.D.R.stored.Supports ⊥ v := by
  obtain ⟨q,-,hq,hq'⟩ := r.splitAt Y
  have : (r.gateAt X ≫ₐ u) ≫ₐ q = v := by
    rw [h.square,Mor.seq_assoc,hq',Mor.seq_aid]
  rw [← this]
  exact ((r.silent.wl _).seq h.quiet_big).seq hq

theorem quiet_root : s.D.R.stored.Supports ⊥ f := by
  obtain ⟨c,hc,rfl⟩ := h.low
  intro m n _
  obtain ⟨m,rfl⟩ := s.U.cls_surjective (X := fun _ => S.Move) m
  obtain ⟨n,rfl⟩ := s.U.cls_surjective (X := fun _ => S.Move) n
  rw [Score.fixed, ← p.move, ← p.move]
  apply congrArg
  funext i
  apply r.orchestra.inj
  change O.ink (O.stored.move _ c) = O.ink (O.stored.move _ c)
  rw [r.orchestra.move,r.orchestra.move]
  apply hc.supports
  intro t ht
  rw [le_bot_iff.mp ht,S.act_bot,S.act_bot]

end Sun

variable (r)

theorem high_in (a : H.arr X Y) (ha : Key.Passive g (ζ.inc.map a)) :
    r.day.Includes k.floor a := by
  let f := k.floor.fixed a
  have hp : Key.Passive g (O.ink (O.ho a)) := by rwa [r.orchestra.horizontal]
  have hf : Above k f := ⟨_,rfl⟩
  refine (show r.Sun X Y f _ _ from
    ⟨⟨O.ho a,hp,r.fixed_high _⟩, hf.wr r.floor _, ?_, ?_⟩)
  · obtain ⟨z,hz⟩ := hp
    have ez : bare k g t z = (s.road t).graphSb (s.D.W.coeff f t) := by
      rw [bare, ← hz,r.graph,r.fixed_high]
    rw [r.orchestra.horizontal, ← ζ.inc.graph] at hz
    have hz' := r.ok.clear z _ hz.symm
    have cc := r.D.x.couple_cut k g t d z
    rw [hz',ez,cyl_root] at cc
    exact cc
  · symm
    exact (s.D.R.stored.supports_top f).commute r.silent disjoint_bot_right

theorem unlocks :
    ∃ U : Filter (Key H), U.NeBot ∧
      ∀ {X Y} (f : H.arr X Y), ∀ᶠ l in U, r.day.Includes k.floor (l.opens f) := by
  obtain ⟨U,hU,h⟩ := r.free
  refine ⟨U,hU,fun {_ _} f => (h (ζ.inc.map f)).mono ?_⟩
  intro l hl
  apply r.high_in
  rw [Key.opens,ζ.inc.map_seq,ζ.inc.map_seq]
  exact hl

variable {r}

/-- The small projected slot must restrict the big one. -/
theorem restrict {z : P.pred (bip X Y)}
    {u : s.SunRay r.big X Y}
    (hu : r.D.x.projected t z = (s.reel t r.big).graphSb (s.D.W.coeff u t))
    (hd : bare k g d z = (s.road d).graphSb (s.D.W.coeff f d)) :
    ∃ a, r.D.x.projected d z = (s.reel t r.small).graphSb a ∧
      a ≫ₐ s.D.W.coeff (r.gateAt Y) t =
        s.D.W.coeff (r.gateAt X) t ≫ₐ s.D.W.coeff u t := by
  obtain ⟨a,ha⟩ := Pocket.Runs.graph (r.ok.runs r.hd r.hd' ⟨le_rfl,r.hd.le⟩) hd
  have hp := r.ok.x.projected_mono r.hd.le r.hdt.le r.ht' z
  rw [ha,hu] at hp
  exact ⟨a,ha,(transport t r.gate).natural_of_graph hp⟩

theorem Sun.paper_small (h : r.Sun X Y f u v) :
    ∃ z : P.pred (bip X Y),
      (∀ b, bare k g b z = (s.road b).graphSb (s.D.W.coeff f b)) ∧
      r.D.x.projected d z = (s.reel t r.small).graphSb (s.D.W.coeff v t) := by
  obtain ⟨z,hz,hu⟩ := h.paper
  obtain ⟨a,ha,e⟩ := restrict hu (hz d)
  rw [← Wires.coeff_seq,h.square,Wires.coeff_seq] at e
  obtain ⟨q,-,-,hq⟩ := r.splitAt Y
  apply_fun (· ≫ₐ s.D.W.coeff q t) at e
  erw [Mor.seq_assoc, ← Wires.coeff_seq,hq,Wires.coeff_aid,Mor.seq_aid,
      Mor.seq_assoc, ← Wires.coeff_seq,hq,Wires.coeff_aid,Mor.seq_aid] at e
  exact ⟨z,hz,by rwa [← e]⟩

variable (r) [H.Sound]

theorem light (c : O.Arrow X Y) (hc : Key.Passive g (O.ink c)) :
    ∃ u v, r.Sun X Y (p.fixed c) u v := by
  obtain ⟨z,hz⟩ := hc
  have e (b) : bare k g b z = (s.road b).graphSb (s.D.W.coeff (p.fixed c) b) := by
    rw [bare,← hz,r.graph]
  obtain ⟨b,hb⟩ := Pocket.Runs.graph r.runs (e t)
  obtain ⟨g',hg,hg'⟩ := r.ok.columns z
  obtain ⟨u,hu,rfl⟩ :=
    hg.graph_lift (s.railF r.big) r.floor b (hg'.trans hb)
  obtain ⟨a,-,ea⟩ := restrict hb (e d)
  obtain ⟨q,hq,-,hq'⟩ := r.splitAt Y
  let v := (r.gateAt X ≫ₐ u) ≫ₐ q
  have ev : s.D.W.coeff v t = a := by
    erw [show v = _ ≫ₐ _ from rfl,Wires.coeff_seq,Wires.coeff_seq, ← ea,
      Mor.seq_assoc, ← Wires.coeff_seq,hq',Wires.coeff_aid,Mor.seq_aid]
  have ht : Above k (r.gateAt X ≫ₐ u) := (r.opened.wl r.floor _).seq r.floor hu
  have hv : Above k v := ht.seq r.floor hq
  refine ⟨u,v,⟨c,⟨z,hz⟩,rfl⟩,hu,?_,?_⟩
  · have zc := r.D.x.couple_cut k g t d z
    rw [e,hb] at zc
    exact zc
  · apply ht.reflect (hv.seq r.floor (r.opened.wl r.floor _)) r.floor r.ht
    rw [Wires.coeff_seq,Wires.coeff_seq,ev,ea]

theorem contains (c : O.Arrow X Y) :
    ∃ l : Key H, ∃ u v, r.Sun _ _
      (k.floor.fixed (l.ascend X).inv ≫ₐ p.fixed c ≫ₐ k.floor.fixed (l.ascend Y).hom) u v := by
  obtain ⟨_,_,h⟩ := r.free
  obtain ⟨l,hl⟩ := (h (O.ink c)).exists
  refine ⟨l,?_⟩
  rw [← r.fixed_high, ← r.fixed_high, ← fixed_seq _ c, ← fixed_seq]
  apply r.light
  rw [r.orchestra.seq,r.orchestra.seq,r.orchestra.horizontal,r.orchestra.horizontal]
  exact hl

theorem dawn_of_spans (sps : r.day.Spans d) : r.day.Dawn d k.floor p where
  rank_big := (r.ok.rail.size r.atBig).trans (div_self r.ht.ne')
  rank_small := r.ok.rail.size r.atSmall
  supports_inc := r.silent
  split_inc := by
    obtain ⟨m,-,hm⟩ := r.returns
    exact ⟨m,hm⟩
  mono_inc e := by
    obtain ⟨m,-,-,hm⟩ := r.returns
    exact monic_of_retract (q := s.D.W.coeff m e)
      (show s.D.W.coeff r.gate e ≫ₐ _ = _ by rw [← Wires.coeff_seq,hm,Wires.coeff_aid];rfl)
  square := Sun.square
  wire := r.wire
  seq a b := Sun.seq a b
  add a b := Sun.add a b
  left Z _ _ _ _ _ h := Sun.left h Z
  tied_len := Pocket.Runs.len r.runs
  tied_bot := r.union.bot
  tied_top := r.union.top
  tied_inf := r.union.inf
  tied_sup := r.union.sup
  tied_mark X := by
    change r.union.Rel _ (s.actSlot t X (r.D.x.extend d t)).range
    rw [r.ok.x.onto_flag r.atSmall]
    exact r.D.x.couple_flag k g t d X
  tied_push h := r.union.push (Sun.coupled h)
  tied_pull h := r.union.pull (Sun.coupled h)
  inc := r.opened
  big := Sun.high
  small := Sun.down
  supports h := ⟨Sun.quiet_root h, Sun.quiet_big h, Sun.quiet_small h⟩
  spans := sps
  unlocks := r.unlocks
  contains := r.contains

end Phase
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
