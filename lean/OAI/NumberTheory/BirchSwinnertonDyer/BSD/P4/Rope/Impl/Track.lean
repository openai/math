module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Tape


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl


open SharedCat
open Relay hiding Step

variable {P : Config} {m c d : Room} {t u : Times}
variable {i K N l k : ℕ} {p : Path m c} {lo hi : ℝ}
variable {g : ℕ} {x : c.I}

lemma stays {e : Relay.Step c d} (near : t x - t c.r ≤ 4.5)
    (fit : e.Fits (lim P) t u) : x.val ∈ d.I := by
  cases e with
  | leaf _ ad | switch ad => exact ad.subset x.2
  | cut => exact x.2
  | drop j ad =>
    refine (ad.mem_iff.mp x.2).resolve_left ?_
    rintro eq
    have h : P.lo ≤ t j - t c.r := fit.allow.1
    rw [eq] at near
    linarith [P.min_le]


namespace Built

lemma begin_path (b : Ticket P m) (hk : i ≤ K) (vm : m.I ⊆ Finset.range N) :
    Built i K N (End.start b).path (here P i _ (roomRoot m)) 3 0 0 0 :=
  ((nil hk vm).cut b.rect).inv
    (here_root _ _ b.rect.isSector (fun _ ht => offset ht.1)) b.rect (stock_here hk)

section

variable (H : Built i K N p (here P g c.I x) l k lo hi)
variable (hg : g ≤ K)
variable {y : d.I} (eq : y.val = x.val)
variable (vd : d.I ⊆ Finset.range N)
include H hg eq vd


lemma drop {j : ℕ} (ad : Adds j d.I c.I) (same : c.r = d.r) (b : Ticket P d)
    (near : ∀ v ∈ b.window, v d.r - v y ∈ Set.Icc (-5) 0) :
    Built i K N ((p.snoc (.drop j ad same)).snoc b.cut)
      (here P g d.I y) (l+5) k lo hi := by
  by_cases root : y.val = d.r
  · have rem : (here P g d.I y).Rem (here P g c.I x) j :=
      ⟨⟨ad.notMem,ad.insert_eq.symm,eq.symm,fun _ _ => rfl⟩, P.F_full g⟩
    refine (((H.shrink rem.shrink (stock_setF (stock_here hg))).step
      (.direct (h := rem.direct) root) rfl (stock_here hg) vd).cut b.rect).pad ?_
    omega
  · have bran : (shape P g d.I y d.r).Branch (shape P g c.I x d.r) j d.r g :=
      ⟨⟨ad.notMem,ad.insert_eq.symm,eq.symm,fun _ _ => rfl⟩, ⟨d.mem, Ne.symm root⟩,
        fun _ _ => rfl⟩
    exact (((H.shrink (here_shape ..) (stock_shape hg)).step
      (.branch (h := bran)) rfl (stock_shape hg) vd).cut b.rect).inv
        (shape_clip P g y _ b.rect.isSector near) b.rect (stock_here hg)


lemma move {e : Relay.Step c d} (plain : e.Plain) (b : Ticket P d)
    (near : t x - t c.r ≤ 4.5) (fit : e.Fits (lim P) t u) (hit : u ∈ b.window) :
    Built i K N ((p.snoc e).snoc b.cut) (here P g d.I y) (l+5) k lo hi := by
  have f (sub : c.I ⊆ d.I) : here P g c.I x ≤ here P g d.I y :=
    P3.Stars.Aster.le_root sub eq.symm (fun _ _ _ => le_rfl)
  cases e with
  | leaf _ ad =>
    exact ((H.step (.leaf (f := f ad.subset) eq.symm)
      rfl (stock_here hg) vd).cut b.rect).pad (by omega)
  | switch ad =>
    exact ((H.step (.switch (f := f ad.subset) eq.symm)
      rfl (stock_here hg) vd).cut b.rect).pad (by omega)
  | cut => cases plain
  | drop _ ad same =>
    refine H.drop hg eq vd ad same b (fun v hv => ?_)
    rw [fit.root_eq, same, ← eq, fit.agree _ (ad.subset y.2) y.2] at near
    have h₁ := (hit.2 y).1
    have h₂ := (hv.2 y).2
    exact ⟨by linarith [mesh_le P],
      sub_nonpos.mpr (hv.1.1.2 _ y.2).le⟩

end

/-- Changing center across advance z. -/
lemma turn {q : End P m c}
    (H : Built i K N q.path (here P g c.I x) l k lo hi)
    (hit : t ∈ q.ticket.window) {z : ℝ} (eq : z = t x - t c.r)
    {g' k' : ℕ}
    (mode : (g'+1 ≤ g ∧ k+1 ≤ k') ∨ (4.5 ≤ z ∧ g' ≤ g + gain z ∧ k ≤ k'))
    (hg : g' ≤ K) :
    Built i K N q.path (here P g' _ (roomRoot c)) (l+2) k'
      (lo + (z - 2 * mesh P)) (hi + (z + 2 * mesh P)) := by
  subst z
  by_cases hn : x.val = c.r
  · rw [hn, sub_self] at mode ⊢
    obtain ⟨glt,klt⟩ := mode.resolve_right (fun h => by norm_num at h)
    refine (H.shrink (b := here P g' _ (roomRoot c))
      ⟨⟨Finset.Subset.rfl,hn,fun _ _ => P.full_mono (by omega)⟩,rfl⟩
      (stock_here hg)).mono (by omega) (by omega) ?_ ?_ <;> linarith [mesh_pos P]
  · have hr := q.ticket.rect
    exact (H.change hn (hit.2 x)
      (mode.imp And.left (fun ⟨a,b,_⟩ => ⟨a,b⟩)) hg
      (mode.imp And.right (fun ⟨a,_,b⟩ => ⟨a,b⟩))).inv
        (here_clip _ _ _ _ hr.isSector (fun _ h => offset h.1) (fun _ h => h.2 x))
        hr (stock_here hg)

end Built

/-- Invariant between steps (possibly before re-centering).
Distance z = start root time minus current window-center time.
Advance errors relative to z. -/
structure At (i K N : ℕ) (q : End P m c) (x : c.I) (g : ℕ)
    (l : ℕ) (z : ℝ) : Prop where
  tier : g ≤ K
  base : i ≤ g
  progress : K ≤ g ∨ (i : ℝ) + z / 4 ≤ g
  built : Built i K N q.path (here P g _ x) l 0
    (z - mesh P * z) (z + mesh P * z)

/-- Invariant after each step and update. -/
def Arrive (i K N : ℕ) (q : End P m c) (l : ℕ) (t u : Times) : Prop :=
  ∃ (x : c.I) (g : ℕ), u x - u c.r ≤ 4.5 ∧ At i K N q x g l (t m.r - u x)

lemma At.update {q : End P m c} (h : At i K N q x g l (t m.r - u x))
    (hit : u ∈ q.ticket.window) :
    Arrive i K N q (l+2) t u := by
  obtain near | far := le_total (u x - u c.r) 4.5
  · exact ⟨x,g,near,h.tier,h.base,h.progress,h.built.pad (by omega)⟩
  generalize hz : u x - u c.r = z at far
  have bg : i ≤ min K (g + gain z) :=
    le_min (h.base.trans h.tier) (h.base.trans (Nat.le_add_right _ _))
  refine ⟨roomRoot c, min K (g + gain z), by simp; norm_num,
    min_le_left .., bg, ?_, ?_⟩
  · rcases h.progress with h'|h'
    · left; omega
    obtain hk|hk := le_total K (g + gain z)
    · left; omega
    right
    rw [min_eq_right hk, Nat.cast_add]
    change (i:ℝ) + (t m.r - u c.r) / 4 ≤ _
    linarith [gain_least z]
  · refine (h.built.turn hit hz.symm
      (.inr ⟨far,min_le_right ..,le_rfl⟩) (min_le_left ..)).mono le_rfl le_rfl ?_ ?_
    all_goals
      simp only
      subst z
      linarith [mul_le_mul_of_nonneg_left far (mesh_pos P).le, mesh_pos P]


lemma Arrive.step {q : End P m c} (h : Arrive i K N q l t u)
    {e : Relay.Step c d} (plain : e.Plain) (b : Ticket P d) (vd : d.I ⊆ Finset.range N)
    {v : Times} (fit : e.Fits (lim P) u v) (hit : v ∈ b.window) :
    Arrive i K N (q.snoc e b) (l+7) t v := by
  obtain ⟨x,g,near,h⟩ := h
  have hd := stays near fit
  refine At.update (x := ⟨x,hd⟩) (g := g) (l := l+5) ?_ hit
  simp only
  rw [← fit.agree x x.2 hd]
  exact ⟨h.tier,h.base,h.progress,h.built.move (d := d) (y := ⟨x,hd⟩) h.tier rfl vd plain b near fit hit⟩


lemma track (hK : i ≤ K)
    (plain : p.All Relay.Step.Plain) (hN : p.On (fun c => c.I ⊆ Finset.range N))
    (τ : Tape P p) (fit : Fits (lim P) (refinePath P p τ).path t u) :
    Arrive i K N (refinePath P p τ) (3 + p.length * 7) t u := by
  induction p generalizing u with
  | nil =>
    refine ⟨roomRoot m,i,by simp; norm_num,?_⟩
    simp only [roomRoot, End.fits_start (b := τ) fit, sub_self, Word.length]
    refine ⟨hK,le_rfl,.inr (by simp),?_⟩
    simp only [mul_zero, sub_zero, add_zero]
    exact Built.begin_path τ hK hN
  | @snoc c d p e ih =>
    change Tape P p × Ticket P d at τ
    change Fits _ ((refinePath P p τ.1).snoc e τ.2).path _ _ at fit
    obtain ⟨v,hp,he⟩ := End.fits_step _ fit
    rw [Word.length, add_mul, one_mul, ← add_assoc]
    have hit := End.last ((refinePath P p τ.1).snoc e τ.2) fit
    exact (ih plain.1 hN.1 τ.1 hp).step plain.2 τ.2 hN.2 he hit

def Speed (i o : ℕ) (lo : ℝ) : Prop :=
  o < i ∨ 4 * ((o : ℝ) - i) + 4.5 < lo

def lower (P : Config) (lo : ℝ) : ℝ := lo - mesh P * (lo + 2)
def upper (P : Config) (hi : ℝ) : ℝ := hi + mesh P * (hi + 2)

private lemma bounds {z d : ℝ} (hd : 0 ≤ d) (hl : lo ≤ z+d) (hu : z+d ≤ hi) :
    lower P lo ≤ z - mesh P * z + (d - 2 * mesh P) ∧
    z + mesh P * z + (d + 2 * mesh P) ≤ upper P hi := by
  have h₁ := mul_nonneg (mesh_pos P).le hd
  constructor
  · unfold lower
    linarith [mul_le_mul_of_nonneg_left hl
      (by linarith [mesh_le P] : 0 ≤ 1 - mesh P)]
  · unfold upper
    linarith [mul_le_mul_of_nonneg_left hu (mesh_pos P).le]


variable {o : ℕ}

lemma Arrive.finish {q : End P m c} (h : Arrive i K N q l t u)
    (hit : u ∈ q.ticket.window)
    (hl : lo ≤ t m.r - u c.r) (hu : t m.r - u c.r ≤ hi)
    (ho : o < K) (speed : Speed i o lo) :
    Built i K N q.path (port P o c) (l+3) 1 (lower P lo) (upper P hi) := by
  obtain ⟨x,g,near,h⟩ := h
  have hg : o < g := by
    rcases h.progress with h'|h'
    · exact ho.trans_le h'
    rcases speed with he|he
    · exact he.trans_le h.base
    · exact_mod_cast (by linarith : (o : ℝ) < g)
  have bd := bounds (P := P) (lo := lo) (hi := hi) (z := t m.r - u x)
    (offset hit.1 _ x.2).1 (by simpa using hl) (by simpa using hu)
  have moved := h.built.turn hit rfl (.inl ⟨hg,le_rfl⟩) ho.le
  exact (moved.mono le_rfl le_rfl bd.1 bd.2).shrink
    (here_endpoint _ le_rfl) (stock_end ho.le)


theorem tracked (hK : i ≤ K) (ho : o < K)
    (plain : p.All Relay.Step.Plain) (hN : p.On (fun c => c.I ⊆ Finset.range N))
    (delay : Delays (lim P) p lo hi) (speed : Speed i o lo)
    (τ : Tape P p) (fit : Fits (lim P) (refinePath P p τ).path t u) :
    Built i K N (refinePath P p τ).path (port P o c) (3 + p.length * 7 + 3)
      1 (lower P lo) (upper P hi) := by
  obtain ⟨t',eq,h⟩ := refine_fits p τ fit
  exact (track hK plain hN τ fit).finish ((refinePath P p τ).last fit)
    (eq ▸ delay.lower h) (eq ▸ delay.upper h) ho speed

/-- Parameters used in compilation. -/
structure Spec (P : Config) where
  i : ℕ
  o : ℕ
  N : ℕ
  lo : ℝ
  hi : ℝ

namespace Spec

variable (s : Spec P)

def cap := max s.i (s.o+1)

abbrev Words (m c : Room) := Cmd s.i m (port P s.o c)

abbrev Commands (m c : Room) :=
  Expr (Step P) (port P s.i m) (port P s.o c)

def Fast := Speed s.i s.o s.lo

structure Input (p : Path m c) : Prop where
  plain : p.All Relay.Step.Plain
  vertices : p.On (fun c => c.I ⊆ Finset.range s.N)
  delays : Delays (lim P) p s.lo s.hi

def Good (l : ℕ) (w : s.Words m c) :=
  GoodWord (stock P s.cap) l s.N 1 (lower P s.lo) (upper P s.hi) w

def Cert (p : Path m c) (τ : Tape P p) (w : s.Words m c) :=
  Sim s.i (refinePath P p τ).path Finset.Subset.rfl w ∧
    s.Good (3 + p.length * 7 + 3) w

open Classical in
/-- Keep the term if it is certifiable; thus we need not explicitly
discard infeasible tapes before simulating. -/
def run (p : Path m c) (τ : Tape P p) : s.Commands m c :=
  if h : ∃ w, s.Cert p τ w then Expr.one h.choose else 0

def path (p : Path m c) : s.Commands m c :=
  ∑ τ, s.run p τ

def code (q : Expr Relay.Step m c) : s.Commands m c :=
  q.subWords s.path


lemma exists_cert (hp : s.Input p) (hs : s.Fast) (τ : Tape P p)
    (fit : Fits (lim P) (refinePath P p τ).path t u) :
    ∃ w, s.Cert p τ w := by
  obtain ⟨_,w,hw⟩ := tracked (K := s.cap) (le_max_left ..) (le_max_right s.i (s.o+1))
    hp.plain hp.vertices hp.delays hs τ fit
  exact ⟨w,hw⟩

def complexity (P : Config) (N l : ℕ) :=
  (3 + l*7 + 3) + (l + (l+1)*(count P * N))

lemma complexity_mono (P : Config) (N : ℕ) : Monotone (complexity P N) := by
  intro a b h
  unfold complexity
  gcongr

lemma path_good (h : p.length ≤ l) :
    (s.path p).All (s.Good (complexity P s.N l)) := by
  rw [path, Expr.all_sum]
  intro τ _
  rw [run]
  split
  · next h' =>
      rw [Expr.all_one]
      exact (show GoodWord .. from h'.choose_spec.2).weaken
        Set.Subset.rfl (by unfold complexity; omega) le_rfl le_rfl le_rfl le_rfl
  · exact Expr.all_zero _

lemma path_card (hp : s.Input p) (h : p.length ≤ l) :
    (s.path p).card ≤ 2 ^ ((l+1)*(count P * s.N)) := by
  calc
    _ ≤ Fintype.card (Tape P p) := by
      rw [path, Multiset.card_sum]
      apply le_trans (Finset.sum_le_card_nsmul _ _ 1 (by
        intro τ _
        rw [run]
        split <;> simp))
      simp
    _ ≤ _ := (tape_count P p hp.vertices).trans (by gcongr)

lemma controls {q : Expr Relay.Step m c} (g : q.All s.Input)
    (h : q.All (fun p => p.length ≤ l)) (hq : q.card ≤ 2 ^ l) :
    GoodExpr (stock P s.cap) (complexity P s.N l) s.N 1
      (lower P s.lo) (upper P s.hi) (s.code q) := by
  rw [code]
  constructor
  · exact (q.all_subWords ..).mpr (h.imp fun _ => s.path_good)
  · apply le_trans (q.card_subWords_le _ _
      (fun _ hx => s.path_card (g _ hx) (h _ hx)))
    apply le_trans (Nat.mul_le_mul_right _ hq)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)

end Spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl
