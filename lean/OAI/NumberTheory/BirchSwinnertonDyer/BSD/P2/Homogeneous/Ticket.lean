module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomRead


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

inductive Ticket {ι : Type} : Term ι → ℝ → Type
  | void {e z} : Ticket e z
  | atom {i z} : Ticket (.atom i) z
  | const {z c} : z ≤ c → Ticket (.const c) z
  | inf {e f z} : Ticket e z → Ticket f z → Ticket (e.inf f) z
  | shift {e z c} : Ticket e (z-c) → Ticket (e.shift c) z
  | scale {e z c} : Ticket e (z/c) → 0 < c → Ticket (e.scale c) z
  | trivial {e z c} : z ≤ 0 → c ≤ 0 → Ticket (.scale e c) z
  | corner {e f z α β} : Ticket e α → Ticket f β → z ≤ α+β → Ticket (e.add f) z
  | split {e f z} : Ticket (.add e f) z → Ticket (.add e f) z → Ticket (.add e f) z

namespace Ticket

variable {ι : Type}

def depth : {e : Term ι} → {z : ℝ} → Ticket e z → ℝ
  | _,_,.void => 0
  | _,_,.atom => 0
  | _,_,.const _ => 0
  | _,_,.inf s t => max s.depth t.depth
  | _,_,.shift s => s.depth
  | _,_,.scale s _ => s.depth
  | _,_,.trivial .. => 0
  | _,_,.corner s t _ => max s.depth t.depth
  | _,_,.split s t => max s.depth t.depth + 1

lemma depth_nonneg {e : Term ι} {z} (T : Ticket e z) : 0 ≤ T.depth := by
  induction T <;> simp only [depth] <;> positivity

/-- Fill in the tree, certifying an entry x in X. Every node has
the ambient bounds (assumed at zero). -/
def Fill {X : Type} [AddCommMonoid X] (ambient : X → Prop) (leaf : ι → ℝ → X → Prop) :
    {e : Term ι} → {z : ℝ} → Ticket e z → X → Prop
  | _,_,.void,x => x = 0
  | _,z,@atom _ i _,x => ambient x ∧ leaf i z x
  | _,_,.const _,x => ambient x
  | _,_,.inf s t,x => s.Fill ambient leaf x ∧ t.Fill ambient leaf x
  | _,_,.shift s,x => s.Fill ambient leaf x
  | _,_,.scale s _,x => s.Fill ambient leaf x
  | _,_,.trivial ..,x => ambient x
  | _,_,.corner s t _,x => s.Fill ambient leaf x ∧ t.Fill ambient leaf x
  | _,_,.split s t,x =>
      ambient x ∧ ∃ y y', y+y' = x ∧ s.Fill ambient leaf y ∧ t.Fill ambient leaf y'

lemma staircase {L : Type*} [CompleteLattice L] [Score.HasGap L]
    {f g : Score L} (hf : f.Bounded) (hg : g.Bounded) (P : L → Prop)
    (mono : ∀ {x y}, x ≤ y → P y → P x)
    (bot : P ⊥) (sup : ∀ {x y}, P x → P y → P (x ⊔ y))
    {z t : ℝ} (h : z < t)
    (meet : ∀ a b : ℝ, z < a+b → P (f.level a ⊓ g.level b)) :
    P ((f+g).level t) := by
  obtain ⟨s,hz,hs⟩ := exists_between h
  obtain ⟨l,_,hl,-⟩ := hf
  obtain ⟨r,_,hr,-⟩ := hg
  obtain ⟨S,hS,cover⟩ := stairs l r hz
  let F (p : ℝ × ℝ) := f.level p.1 ⊓ g.level p.2
  have ok : P (S.sup F) := Finset.sup_induction bot
    (fun _ hx _ ↦ sup hx) (fun p hp ↦ meet _ _ (hS p hp))
  refine mono ((Score.level_le_strict _ hs).trans (Score.strict_add_le_iff.mpr ?_)) ok
  intro a b hab
  obtain ⟨p,hp,ha,hb⟩ := cover a b hab.le
  have up {f : Score L} {l a x : ℝ} (hl : Score.const l ≤ f) (ha : x ≤ max l a) :
      f.level a ≤ f.level x := by
    rcases le_max_iff.mp ha with ha|ha
    · exact le_trans ((Score.const_le_iff _).mp hl ▸ le_top) (f.antitone ha)
    exact f.antitone ha
  exact (inf_le_inf (up hl ha) (up hr hb)).trans (Finset.le_sup (f := F) hp)

variable {σ : Scale} {c : Coords σ} {F : Level} {p : Pole}
  (v : ι → Score (Subobject (room c F p)))

def Issued (e : Term ι) (z : ℝ) (S : Subobject (room c F p)) : Prop :=
  ∃ T : Ticket e z,
    ∀ (ambient : ∀ n : ℕ, (c n → Qbar) → Prop)
      (leaf : ∀ n : ℕ, ι → ℝ → (c n → Qbar) → Prop),
      (∀ {I : Index} {x : Lists I c}, BB σ F p x →
        ∀ᶠ r in pairs σ I, ambient r.n (delta x r)) →
      (∀ i ∈ e.vars, ∀ s t, s < t → ∀ {I : Index} {x : Lists I c},
        BB σ F p x → In (roomRead c F p I x) ((v i).level t) →
        ∀ᶠ r in pairs σ I, leaf r.n i s (delta x r)) →
      ∀ {I : Index} {x : Lists I c}, BB σ F p x → In (roomRead c F p I x) S →
        ∀ᶠ r in pairs σ I, T.Fill (ambient r.n) (leaf r.n) (delta x r)

lemma bot (hp : p.Valid F) {e z} : Issued v e z ⊥ := by
  refine ⟨.void,?_⟩
  intro _ _ _ _ _ _ hx hin
  have eq := (in_bot.mp hin).trans (roomRead_zero hp).symm
  filter_upwards [(cost_sub_zero_iff_pairs ..).mp ((roomRead_eq hp hx BB.zero).mp eq)]
    with r h
  rw [Fill,h]
  exact sub_self _

lemma sup (hp : p.Valid F) {e f z U V}
    (hu : Issued v (.add e f) z U) (hv : Issued v (.add e f) z V) :
    Issued v (.add e f) z (U ⊔ V) := by
  obtain ⟨T,hu⟩ := hu
  obtain ⟨T',hv⟩ := hv
  refine ⟨T.split T',?_⟩
  intro a l ha hl I x hx hin
  obtain ⟨y,y',hi,hi',eq⟩ := in_sup.mp hin
  obtain ⟨y,hy,rfl⟩ := roomRead_surj hp y
  obtain ⟨y',hy',rfl⟩ := roomRead_surj hp y'
  rw [← roomRead_add hp hy hy', roomRead_eq hp (hy.add hy') hx, cost_sub_zero_iff_pairs] at eq
  filter_upwards [ha hx,eq,hu a l ha hl hy hi,hv a l ha hl hy' hi'] with r hb h hr hr'
  rw [Fill]
  rw [delta_add] at h
  exact ⟨hb,_,_,h,hr,hr'⟩

/-- Fixed trees at weakened thresholds, for the differences of rows
(an eventual result in the pairs filter, which uses the negligible-cost
equivalence to classify rows). -/
theorem issue (hp : p.Valid F) (hv : ∀ i, (v i).Bounded)
    (e : Term ι) {z t} (h : z < t) :
    Issued v e z ((e.eval v).level t) := by
  induction e generalizing z t with
  | atom i =>
    refine ⟨.atom,?_⟩
    intro a l ha hl _ _ hx hin
    filter_upwards [ha hx,hl i (by simp) _ _ h hx hin] with r hb hi
    exact ⟨hb,hi⟩
  | const b =>
    rw [Term.eval,Score.level_const]
    split
    next ht => exact ⟨.const (h.le.trans ht),fun _ _ ha _ _ _ hx _ ↦ ha hx⟩
    next => exact bot v hp
  | inf e f ie if' =>
    obtain ⟨T,hT⟩ := ie h
    obtain ⟨T',hT'⟩ := if' h
    refine ⟨T.inf T',?_⟩
    intro a l ha hl _ _ hx hin
    obtain ⟨hi,hi'⟩ := in_inf.mp hin
    exact (hT a l ha (fun i hm ↦ hl i (by simp [hm])) hx hi).and
      (hT' a l ha (fun i hm ↦ hl i (by simp [hm])) hx hi')
  | shift _ b ih =>
    obtain ⟨T,hT⟩ := ih (sub_lt_sub_right h b)
    exact ⟨T.shift,hT⟩
  | scale _ b ih =>
    rw [Term.eval]
    obtain hb|hb := lt_or_ge 0 b
    · rw [Score.level_scale _ hb]
      obtain ⟨T,hT⟩ := ih ((div_lt_div_iff_of_pos_right hb).mpr h)
      exact ⟨T.scale hb,hT⟩
    rw [Score.scale_of_nonpos _ hb]
    change Issued _ _ _ ((Score.const 0).level _)
    rw [Score.level_const]
    split
    next ht => exact ⟨.trivial (h.le.trans ht) hb,fun _ _ ha _ _ _ hx _ ↦ ha hx⟩
    next => exact bot v hp
  | add e f ie if' =>
    refine staircase (e.bounded_eval hv) (f.bounded_eval hv) _ ?_ (bot v hp) (sup v hp) h ?_
    · rintro _ _ hle ⟨T,hT⟩
      exact ⟨T,fun a l ha hl _ _ hx hin ↦ hT a l ha hl hx (hin.mono hle)⟩
    intro α β hab
    obtain ⟨γ,hγ,hα⟩ := exists_between (show z-β < α by linarith)
    obtain ⟨T,hT⟩ := ie hα
    obtain ⟨T',hT'⟩ := if' (show z-γ < β by linarith)
    refine ⟨T.corner T' (by linarith),?_⟩
    intro a l ha hl _ _ hx hin
    obtain ⟨hi,hi'⟩ := in_inf.mp hin
    exact (hT a l ha (fun i hm ↦ hl i (by simp [hm])) hx hi).and
      (hT' a l ha (fun i hm ↦ hl i (by simp [hm])) hx hi')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Ticket
