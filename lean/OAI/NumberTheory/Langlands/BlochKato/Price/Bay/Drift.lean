module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Post
public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.InflateAPI

/-!
# Ultralimits of strict ticket assignments
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

open Filter Topology

namespace Drift

variable {k : Type} [NormedField k] [IsUltrametricDist k]
variable {A : Site (o k)} {m : Mirror A} {s : Set ℝ} {w : Weight A} {b : ℝ}

variable {J : Type} {U : Ultrafilter J} {C : J → Room k s} {D : Room k s}
variable (N : Ultra.Limit U C D) (L : ∀ n, Line m (C n).toPre)

lemma strict (i : s) (f : ∀ n, A.R → ((C n).S i).R)
    (e : ∀ᶠ n in U, Strict A ((C n).S i) (f n)) :
    Strict A (D.S i) (fun x => N.site i (fun n => f n x)) where
  add x y := by rw [← map_add,N.site_eq]; exact e.mono (fun _ a => a.add x y)
  smul x y := by rw [← map_smul,N.site_eq]; exact e.mono (fun _ a => a.smul x y)
  mul x y := by rw [← N.mul,N.site_eq]; exact e.mono (fun _ a => a.mul x y)
  obj h := (N.obj ..).2 (e.mono fun _ a => a.obj h)
  t x y := by rw [← N.t,N.site_eq]; exact e.mono (fun _ a => a.t x y)
  e := by rw [← N.e,N.site_eq]; exact e.mono (fun _ a => a.e)
  L x := by rw [← N.L,N.site_eq]; exact e.mono (fun _ a => a.L x)
  Rho x := by rw [← N.Rho,N.site_eq]; exact e.mono (fun _ a => a.Rho x)
  braid x y := by rw [← N.B,N.site_eq]; exact e.mono (fun _ a => a.braid x y)
  assoc x y z := by rw [← N.A,N.site_eq]; exact e.mono (fun _ a => a.assoc x y z)

open scoped Classical in
def pick (x : ∀ n, (C n).V) : D.V := if h : ∃ v, N.rep x v then h.choose else 0

def line : Line m D.toPre where
  leave i x := N.site i (fun n => (L n).leave i x)
  arrive i x := N.site i (fun n => (L n).arrive i x)
  tie i x := N.site i (fun n => (L n).tie i x)
  ticket i j x := pick N (fun n => (L n).ticket i j x)

variable {i j l : s}

def Tracks (i j : s) :=
  ∀ x, N.rep (fun n => (L n).ticket i j x) ((line N L).ticket i j x)

lemma tracks (e : ∀ᶠ n in U, (L n).Pair i j)
    (p : ∀ᶠ n in U, (L n).Prices (C n).charge w b i j) :
    Tracks N L i j := by
  intro x
  have ex : ∃ y, N.rep (fun n => (L n).ticket i j x) y := by
    apply N.lift {i.val,j.val}
    · simp only [Finset.coe_insert,Finset.coe_singleton]
      exact e.mono fun _ a => a.lives x
    · exact ⟨_,p.mono fun _ a => a.bound x⟩
  change N.rep _ (pick _ _)
  rw [pick,dite_eq_left ex]
  exact ex.choose_spec

lemma pair (t : Tracks N L i j) (e : ∀ᶠ n in U, (L n).Pair i j) :
    (line N L).Pair i j where
  leave := strict N i _ (e.mono fun _ a => a.leave)
  arrive := strict N j _ (e.mono fun _ a => a.arrive)
  unit := (N.eq (t _) N.unit).2 (e.mono fun _ a => a.unit)
  t x y := (N.eq (t _) (N.tensor (t x) (t y))).2 (e.mono fun _ a => a.t x y)
  add x y := (N.eq (t _) (N.add (t x) (t y))).2 (e.mono fun _ a => a.add x y)
  smul c x := (N.eq (t _) (N.smul (t x) _)).2 (e.mono fun _ a => a.smul c x)
  put x y := (N.eq (N.act (t x) i (fun n => (L n).leave i (m.send y))) (t _)).2
    (e.mono fun _ a => a.put x y)
  get x y := (N.eq (N.act (t y) j (fun n => (L n).arrive j x)) (t _)).2
    (e.mono fun _ a => a.get x y)
  lives x := (N.lives (t x) _).2 (e.mono fun _ a => a.lives x)

lemma trio (x : Tracks N L i j) (y : Tracks N L j l) (z : Tracks N L i l)
    (e : ∀ᶠ n in U, (L n).Trio i j l) :
    (line N L).Trio i j l where
  left p := by
    simp only [line]
    rw [← N.e, ← N.mul, N.site_eq]
    exact e.mono fun _ a => a.left p
  right hp := by
    simp only [line]
    rw [← N.t, ← N.mul, N.site_eq]
    exact e.mono fun _ a => a.right hp
  cap {p} hp :=
    (N.eq
      (N.act (N.act (N.act (N.tensor (x p) (y p)) j (fun n => (L n).tie j p))
        l (fun n => (L n).arrive l (A.L p)))
        i (fun n => (L n).leave i (m.send (A.Rinv p))))
      (z p)).2 (e.mono fun _ a => a.cap hp)

lemma prices (t : Tracks N L i j) (p : ∀ᶠ n in U, (L n).Prices (C n).charge w b i j) :
    (line N L).Prices D.charge w b i j where
  bound x := le_of_tendsto (N.price (t x)) (p.mono fun _ a => a.bound x)
  exact {x} hx := tendsto_nhds_unique_of_eventuallyEq (N.price (t x)) tendsto_const_nhds
    (p.mono fun _ a => a.exact hx)
  whole hi hj x := tendsto_nhds_unique_of_eventuallyEq (N.price (t x)) tendsto_const_nhds
    (p.mono fun _ a => a.whole hi hj x)

lemma limit [UltraAPI] (hs : s.Nonempty) (control : WidthControl m w b s)
    (pairs : ∀ {i j : s}, i < j → ∀ᶠ n in U, (L n).Pair i j)
    (prices' : ∀ {i j : s}, i < j → ∀ᶠ n in U, (L n).Prices (C n).charge w b i j)
    (trios : ∀ {i j l : s}, i < j → j < l → ∀ᶠ n in U, (L n).Trio i j l) :
    Sends m w b s := by
  have lt {i j : s} (e : i < j) : ∀ᶠ n in U, (C n).width {i.val,j.val} ≤ b := by
    filter_upwards [pairs e,prices' e] with n p r
    exact control.pair _ _ e p r
  have any (i j : s) : ∀ᶠ n in U, (C n).width {i.val,j.val} ≤ b := by
    rcases lt_trichotomy i j with e|rfl|e
    · exact lt e
    · simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
      exact Eventually.of_forall (fun _ => control.single _ _)
    · simp only [Finset.pair_comm i.val]
      exact lt e
  obtain ⟨D,⟨N⟩⟩ := UltraAPI.limit hs U C
    (fun i hi j hj => ⟨_,any ⟨i,hi⟩ ⟨j,hj⟩⟩)
  have tk {i j : s} (e : i < j) := tracks N L (pairs e) (prices' e)
  exact ⟨D,line N L,
    ⟨fun e => pair N L (tk e) (pairs e),
     fun e f => trio N L (tk e) (tk f) (tk (e.trans f)) (trios e f)⟩,
    fun e => prices N L (tk e) (prices' e)⟩

theorem spread [InflateAPI] [UltraAPI] (hs : Stops s) (control : WidthControl m w b s)
    (fin : ∀ t, Stops t → t.Finite → Sends m w b t) : Sends m w b s := by
  let patch (n : Finset s) : Set ℝ := insert 0 (insert 1 (Subtype.val '' (n : Set s)))
  have sub (n) : patch n ⊆ s := by
    rintro _ (rfl|rfl|⟨i,_,rfl⟩)
    · exact hs.zero
    · exact hs.one
    · exact i.2
  have stops (n) : Stops (patch n) :=
    ⟨.inl rfl,.inr (.inl rfl),fun h => hs.bounds (sub _ h)⟩
  have small (n : Finset s) : (patch n).Finite :=
    (((n.finite_toSet).image _).insert _).insert _
  choose C L good paid using fun n => fin (patch n) (stops n) (small n)
  choose D g _ using fun n => InflateAPI.inflate (C n) ⟨_,(stops n).zero⟩ (sub n)
  let f n := Post.of_hom (g n).toHom
  let U : Ultrafilter (Finset s) := Ultrafilter.of atTop
  have ev (i : s) : ∀ᶠ n in U, i.val ∈ patch n := by
    apply (Ultrafilter.of_le atTop)
    apply mem_of_superset (mem_atTop {i})
    exact fun _ e => Or.inr (Or.inr ⟨i,e (Finset.mem_singleton_self _),rfl⟩)
  refine limit (U:=U) (fun n => (f n).line (L n)) ⟨_,hs.zero⟩ control ?_ ?_ ?_
  · intro i j e
    filter_upwards [ev i, ev j] with n hi hj
    exact (f n).pair (i:=⟨_,hi⟩) (j:=⟨_,hj⟩) ((good n).pair e)
  · intro i j e
    filter_upwards [ev i, ev j] with n hi hj
    exact (f n).prices_preserve (i:=⟨_,hi⟩) (j:=⟨_,hj⟩) (g n).preserves (paid n e)
  · intro i j l e e'
    filter_upwards [ev i, ev j, ev l] with n hi hj hl
    exact (f n).trio (i:=⟨_,hi⟩) (j:=⟨_,hj⟩) (l:=⟨_,hl⟩) ((good n).trio e e')
