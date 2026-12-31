module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Visit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Flash
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Resize
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Station
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater.Back.Lift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra

/-!
# Static lacing through batteries
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open scoped WindowOp
open Display Showroom Palet

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
    {V : UFrame M} {S : Slots B D V} {a : Band D}
    {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
    {R : Stage B} {d : ℝ}

def Balloons (B : Cloud) : Prop :=
  ∀ F : B.N, B.W.rank F = 1 → ∃ E, B.W.rank E = 1 ∧
    Nonempty (IsoA (cell E) (cell (F ⊗ₒ E)))

variable {A : Rig S a U}

structure One (A : Rig S a U) (X : A.actor.op.N) : Prop where
  rank : A.actor.op.W.rank X = 1
  each (i) : B.op.W.rank (room B U i X) = 1

section
omit [Wires.ExtensionKit]
theorem one {X : A.actor.op.N} (each : ∀ i, B.op.W.rank (room B U i X) = 1) :
    One A X :=
  ⟨tendsto_nhds_unique (U.tendsto_brew_rank (fun _ => B) X.unop)
    (tendsto_const_nhds.congr fun i => (each i).symm), each⟩

theorem One.tensor {X Y : A.actor.op.N} (h : One A X) (k : One A Y) : One A (X ⊗ₒ Y) :=
  one fun i => (B.op.R.rank_tensor (room B U i X) (room B U i Y)).trans (by rw [h.each,k.each,mul_one])


private theorem puff (vol : Balloons B.op) {F : A.actor.op.N} (h : One A F) :
    ∃ E : A.actor.op.N, One A E ∧ Nonempty (Scene.Back.FloorIso B U E (F ⊗ₒ E)) := by
  choose E hE k using fun i => vol _ (h.each i)
  let e := U.feed (fun _ => B) (fun i => (E i).unop) ⟨1,.of_forall fun i => (hE i).le⟩
  exact ⟨e.op, one hE, ⟨fun i => (k i).some⟩⟩
end


private abbrev Clasp {A : Cloud} (F E : A.N) :=
  IsoA (cell E) (cell F ⊗ₒ cell E)

private abbrev wrap {A : Cloud} {Y F X E : A.N} (p : Mid A X (Y ⊗ₒ F)) (w : Spin X)
    (i : Clasp F E) : Spin Y :=
  buckle p w i

section
variable {T : Stage A.actor.op} {R' : Stage B.op} {r : W.Reindex U}
    {q : Sight T R' r}
    {Y F X E : A.actor.op.N}

private lemma clasp {i : Clasp F E}
    {s : ∀ j, Clasp (room B U (r j) F) (room B U (r j) E)}
    (hi : q.MatchesArrow (X := F ⊗ₒ E) d i.inv (fun j => (s j).inv)) (X) :
    q.MatchesArrow (X := F ⊗ₒ (X ⊗ₒ E)) (Y := X ⊗ₒ E) d (strap (cell X) i).inv
      (fun j => (strap (cell (room B U (r j) X)) (s j)).inv) := by
  exact (((q.wire d (tAssoc F X E).inv).seq ((q.wire d (tBraid X F).inv).wr E)).seq
    (q.wire d (tAssoc X F E).hom)).seq (hi.wl X)


private lemma wrapped {i : Clasp F E}
    {s : ∀ j, Clasp (room B U (r j) F) (room B U (r j) E)}
    {p : Mid A.actor.op X (Y ⊗ₒ F)} {ps} (hp : q.MatchesArrow d p ps)
    {w : Spin X} {ws} (hw : Matches q d w ws)
    (hi : q.MatchesArrow (X := F ⊗ₒ E) d i.inv (fun j => (s j).inv)) :
    Matches q d (wrap p w i) (fun j => wrap (ps j) (ws j) (s j)) := by
  obtain ⟨v,hv,e⟩ := hw
  simp only [e]
  let G := tip w
  exact ⟨_, (hv.wr E).seq ((q.wire d (tAssoc X G E).hom).seq
    ((hp.wr (G ⊗ₒ E)).seq ((q.wire d (tAssoc Y F _).hom).seq ((clasp hi G).wl Y)))),
    fun _ => rfl⟩
end

abbrev PaidRead {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d)
    {Y X F : A.N} (p : Mid A X (Y ⊗ₒ F)) (x : Spin Y) : Prop :=
  A.W.rank (tip x) = 1 ∧ (rawGear T hd).c.Reads (Y := cell Y) (P := cell X) (cell F) p x


omit [Serre.Available] [Brew] [Blend] in
private lemma read_wrap {A : Cloud} [A.Central] (T : Stage A) {hd : 0 < d}
    {Y X F E : A.N} (p : Mid A X (Y ⊗ₒ F)) (i : Clasp F E)
    {w : Spigot X} (h : w.Rotor A.W.rank) (e : A.W.rank E = 1) :
    PaidRead T hd p (wrap p (centered A w) i) := by
  have c := centered_rotor A h
  refine ⟨(A.R.rank_tensor w.carrier E).trans (by rw [h.rank,e,mul_one]),
    reads_buckle _ ?_ ((rank_raw _ _ E).trans e) i⟩
  have eq : (rawGear T hd).c.rank = A.center.W.rank :=
    funext T.door.center.rank_eq
  rwa [eq]


variable [U.CI] {T : Theater L R}

abbrev eve (L : Slide S a) (U : UFrame I) [U.CI] := (L.rig U).actor.op
abbrev station (k : T.Back) (U : UFrame I) [U.CI] := (k.scene U).act.minus
abbrev east (k : T.Back) := k.raw.minus

theorem lacings (k : T.Back) (v : L.Valid P)
    (vol : Balloons B.op) (supply : Spigot.Supply B.op.W.rank)
    {Y X F : (eve L U).N} (h : One (L.rig U) F)
    (hd : 0 < d) (p : Mid (eve L U) X (Y ⊗ₒ F)) :
    ∃ x, PaidRead (station k U) hd p x ∧
      ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J)
        (ps : ViaMid B r X (Y ⊗ₒ F)),
        (k.sight v r z).MatchesArrow d p ps →
          ∃ ys, Matches (k.sight v r z) d x ys ∧ ∀ j,
            PaidRead (Y := room B U (r j) Y) (X := room B U (r j) X) (F := room B U (r j) F)
              (east k) hd (ps j) (ys j) := by
  obtain ⟨E,hE,⟨s⟩⟩ := puff vol h
  let i : Clasp F E := (k.scene U).seatIso (v.holds U) s
  obtain ⟨w,hw,hs⟩ := static_rotor U (L.rig U) supply X
  refine ⟨_, read_wrap (station k U) p i hw hE.rank, ?_⟩

  intro J W _ r z ps hp
  let ws := fun j => centered B.op (part U (L.rig U) (r j) w)
  have hw : Matches (k.sight v r z) d (centered (eve L U) w) ws :=
    ⟨_, (k.sight v r z).wire d w.val, fun _ => rfl⟩
  have hi : (k.sight v r z).MatchesArrow (X := F ⊗ₒ E) d i.inv (fun j => (s (r j)).inv) :=
    k.match_seat v r z _ d
  exact ⟨_, wrapped hp hw hi, fun j => read_wrap _ _ _ (hs (r j)) (hE.each (r j))⟩

omit [Serre.Available] [Brew] [Blend] in
lemma tenant_read {A : Cloud} [A.Central] {T : Stage A} {hd : 0 < d} {Y F X : A.N}
    {p : Mid A X (Y ⊗ₒ F)} {x} (h : PaidRead T hd p x) (r : A.W.rank F = 1) :
    Tenant (g := rawGear T hd) (shelf T hd) (cell F) ((T.edge d p).range) x := by
  rw [← Mor.push_top]
  exact tenant_reads ((rank_raw _ _ F).trans r) h.2

private abbrev rotate {A : Cloud} {Y F E X : A.N} (f : Mid A X ((Y ⊗ₒ F) ⊗ₒ E)) :
    Mid A X (Y ⊗ₒ (F ⊗ₒ E)) :=
  f ≫ₐ (tAssoc (cell Y) (cell F) (cell E)).hom

omit [Serre.Available] [Brew] [Blend] in
private lemma tenancy {A : Cloud} [A.Central] {T : Stage A} {hd : 0 < d} {Y F E X : A.N}
    (f : Mid A X ((Y ⊗ₒ F) ⊗ₒ E)) {x} (h : PaidRead T hd (rotate f) x)
    (r : A.W.rank (F ⊗ₒ E) = 1) :
    Tenant (g := rawGear T hd) (shelf T hd) (cell (F ⊗ₒ E))
      (carry T hd (tAssoc ..).hom ((T.edge d f).range)) x := by
  have h' := tenant_read h r
  unfold rotate at h'
  erw [Stage.edge_seq, Mor.range_seq] at h'
  exact h'

theorem laced (k : T.Back) (v : L.Valid P) (sep : Display.Separable a P)
    (vol : Balloons B.op) (supply : Spigot.Supply B.op.W.rank)
    {hd : 0 < d} {Y F : (eve L U).N} (h : One (L.rig U) F)
    {u : (station k U).Cut d (Y ⊗ₒ F)} (on : (station k U).door.On hd u) :
    ∃ x : Spin Y, (eve L U).W.rank (tip x) = 1 ∧
      Tenant (g := rawGear (station k U) hd) (shelf (station k U) hd) (cell F) u x ∧
      ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J),
        ∃ ys, Chord (k.sight v r z) hd x u ys := by
  obtain ⟨E,f,fs,hE,hEi,range,banner⟩ := k.lift v sep on

  have rf := h.tensor (Y := E) ⟨hE,hEi⟩
  obtain ⟨x,rx,pair⟩ := lacings k v vol supply rf hd (rotate f)
  have t := tenancy f rx rf.rank
  rw [range] at t
  refine ⟨x, rx.1, tenant_drop ((rank_raw _ _ E).trans hE) on t, ?_⟩
  intro J W _ r z
  obtain ⟨ys,m,p⟩ := pair r z _ ((banner.print r z).seq ((k.sight v r z).wire d (tAssoc Y F E).hom))

  have b := carry_assoc (banner.range r z hd)
  rw [range] at b
  exact ⟨ys, m, fun j => (p j).1, E, hE, fun j => hEi (r j), _, b,
    fun j => tenancy (Y := room B U (r j) Y) (F := room B U (r j) F) (E := room B U (r j) E)
      (fs (r j) (z j)) (p j) (rf.each (r j))⟩

abbrev readout {A : Cloud} [A.Central] (S' : Stage A) (hd : 0 < d) {X Y Z : A.N}
    (f : Mid A (X ⊗ₒ Y) Z) (a : S'.Cut d X) (b : S'.Cut d Y) (c : S'.Cut d Z) : Test :=
  ⟨rawGear S' hd, shelf S' hd, cell X, cell Y, cell Z, f, a, b, c⟩

variable (k : T.Back) (v : L.Valid P)
    (sep : Display.Separable a P)
    (vol : Balloons B.op) (supply : Spigot.Supply B.op.W.rank)
    {hd : 0 < d}
    {X Y Z : (eve L U).N}
    {f : Mid (eve L U) (X ⊗ₒ Y) Z}
    {l : (station k U).Cut d X} {b : (station k U).Cut d Y} {c : (station k U).Cut d Z}

include sep vol supply in
theorem lights [SemiRotorKit.{0,0}]
    (st : Stock (g := rawGear (station k U) hd) (shelf (station k U) hd))
    [W.CI] (r : W.Reindex U) (z : a.Ends J) {fs ls bs cs}
    (hf : (k.sight v r z).MatchesArrow d f fs)
    (hl : (k.sight v r z).Matches hd l ls)
    (hb : (k.sight v r z).Matches hd b bs)
    (hc : (k.sight v r z).Matches hd c cs) :
    (readout (station k U) hd f l b c).Beams W (fun j =>
      readout (east k) hd (fs j) (ls j) (bs j) (cs j)) := by
  apply Test.beams_of_flash st (fun e => One (L.rig U) ((eve L U).decenter e))

  · intro F o
    let e := (eve L U).decenter F
    obtain ⟨G,H,g,hH,i⟩ := resize U (L.rig U) e.unop
      (((rank_raw (station k U) hd e).symm).trans o)
    exact ⟨cell G.op, cell H.op, (rank_raw (station k U) hd G.op).trans g,
      one (X := H.op) hH, i⟩
  · intro F one _ u on
    obtain ⟨x,_,tx,connect⟩ := laced k v sep vol supply (hd := hd) (Y := Y) one (u := u) on
    obtain ⟨ys, h⟩ := connect r z
    obtain ⟨s, ok, _, ls, lim⟩ := h.tender hb
    obtain ⟨_, ls', lim'⟩ := h.1.rental hf hl hc
    exact ⟨x, tx, fun j => ⟨cell (s j).E, (s j).trim, ys j⟩, .of_forall ok,
      fun ε he => lim.eventually (ge_mem_nhds (ls.trans_lt (lt_add_of_pos_right _ he))),
      fun ε he => lim'.eventually (ge_mem_nhds (ls'.trans_lt (lt_add_of_pos_right _ he)))⟩

include sep vol supply in
lemma lace {u : (station k U).Cut d Y} (on : (station k U).door.On hd u) :
    let F := tUnit (eve L U).N
    ∃ x : Spin Y, (eve L U).W.rank (tip x) = 1 ∧
      Tenant (g := rawGear (station k U) hd) (shelf (station k U) hd) (cell F)
        (band (station k U) hd u F) x ∧
      ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J),
        ∃ ys, Chord (k.sight v r z) hd x (band (station k U) hd u F) ys := by
  intro F
  apply laced k v sep vol supply (one (A := L.rig U) (X := F) fun _ => B.op.R.rank_unit)
  exact ((station k U).door.cyl F on.pair).on


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
