module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Hall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tune.Clearance

/-! ## Record -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum Filter Tune
variable {d : Drum C.R (Cab k)} {A : Artist h d}
variable {w w' : I × Cab k → Wrd ↥s} {n m : NT u s}

abbrev Token.page (x : h.Token u w [] n) (d : Drum C.R (Cab k)) :
    Page Bare (h.placed d w n) :=
  ⟨fun _ => x.read _⟩

abbrev Hatch.page (g : h.Hatch u) (x : h.Token u w g.ps n) (d : Drum C.R (Cab k)) :
    Page (g.casing d) (h.placed d w n) :=
  ⟨fun _ => g.see _ x⟩

abbrev centerPage (h : C.Covers G s) (d : Drum C.R (Cab k)) (I : Type) :
    Page Bare (h.center d I) :=
  ⟨fun _ => h.centerRead⟩

lemma pulse_equivar {X Y : (h.wx u).vp}
    {a : (h.pulse u d).Hom X X} {b : (h.pulse u d).Hom Y Y}
    {f : X ⟶ Y} {g}
    (eq : (d.tempo u).Equivar g a b)
    (e : g = (h.span u d).map f) :
    (h.pulse u d).Equivar f a b :=
  by subst g; exact eq

variable (A)

structure Record (x : h.Token u w [] n) (a : (h.pulse u d).Hom x.obj x.obj) : Prop where
  song : Song u A Bare (h.placed d w n)
  solves : Solves (u := u) A (x.page d) a

structure TrackSlot (g : h.Hatch u) (x : h.Token u w g.ps n)
    (a : (h.pulse u d).Hom x.obj x.obj) : Prop where
  song : Song u A (g.casing d) (h.placed d w n)
  solves : Solves (u := u) A (g.page x d) a

lemma record (x : h.Token u w [] n) (p : h.Hall w n) :
    ∃ a, Record A x a := by
  have s := (voice A p x.still).song
  obtain ⟨_,q⟩ := s.solves (x.page d)
  exact ⟨_,s,q⟩

variable {A}

lemma Record.inc {x : h.Token u w [] n} {y : h.Token u w [] m}
    {a b} (p : Record A x a) (q : Record A y b) (l : n ≤ m) :
    (h.pulse u d).Equivar (x.inc y l) a b := by
  refine pulse_equivar (p.solves.ivory q.solves p.song q.song
    ⟨fun _ => .up _ _ (h.ground_mono _ _ l)⟩
    (fun _ => Licence.clear_up (h.ground_mono _ _ l))) ?_
  funext; exact x.read_inc y l _

lemma Record.step {x : h.Token u w [] n}
    (r : J → I) (hr : Lin v (u ∘ r)) {a b}
    (p : Record A x a) (q : Record A (x.pull r hr) b) :
    (h.pulse v d).Equivar (x.cmp r hr).hom ((stitch d h r hr).edge a) b := by
  refine pulse_equivar ((p.solves.pull r hr).ivory q.solves q.song q.song
    ⟨fun _ => .up _ _ le_rfl⟩ (fun _ => Licence.clear_up le_rfl)) ?_
  funext i j l; exact x.read_cmp r hr (i,l)

lemma solves_beat (u : I → ℝ) {p : d.pedal} (hp : A.Founded p) :
    Solves (u := u) A (h.centerPage d I) (d.beat u p) := by
  have f : Fits A Bare (h.center d I) (h.center d I) := fun _ => Scope.centerFits _
  have e : d.beat u p = (h.centerPage d I).shout (h.centerPage d I) u f := by
    unfold beat Page.shout
    congr 1
    funext i j e
    exact hp j e
  erw [e]
  exact (center_voice A u).song.self f

lemma Record.entry {p : d.pedal} (hp : A.Founded p)
    {a} (r : Record A (h.heart u) a) :
    (h.pulse u d).Equivar (h.entry u) a (d.beat u p) := by
  refine pulse_equivar (r.solves.ivory (solves_beat u hp) r.song (center_voice A u).song
    ⟨fun _ => .up _ _ (h.heart_low _ _)⟩
    (fun _ => Licence.clear_up (h.heart_low _ _))) ?_
  funext i j p; exact h.heart_map u (i,p)

variable {g : h.Hatch u}

lemma TrackSlot.eval {x : h.Token u w g.ps n} {y : h.Token u w' g.ps m}
    {a b} (p : TrackSlot A g x a) (q : TrackSlot A g y b)
    {f : ∀ p, WOp (w p) (w' p)} {d₀}
    (hf : (h.wx u).station.Has g.ps d₀ f)
    (sg : ∀ p, (f p).Single (g.gate.key p)) (mf : FixedMat f)
    (l : h.tm u n + d₀ ≤ h.tm u m) :
    (h.pulse u d).Equivar (x.fly y f l) a b := by
  refine pulse_equivar (p.solves.map q.solves p.song q.song
    ⟨fun _ => g.op _ hf sg l⟩
    (fun _ => g.same_tip hf sg l x.still y.still mf _ _ _)) ?_
  funext i j k; exact g.fly (i,k) hf sg l x y

lemma Record.track {x : h.Token u w [] n} {y : h.Token u w g.ps n}
    {a b} (p : Record A x a)
    (e : IsSplitEpi (x.proj y))
    (q : (h.pulse u d).Equivar (x.proj y) a b)
    (s : Song u A (g.casing d) (h.placed d w n)) :
    TrackSlot A g y b := by
  obtain ⟨c,hc⟩ := s.solves (g.page y d)
  have eq : b = c := by
    refine q.unique_target (pulse_equivar (s.hole p.solves hc) ?_)
    funext i j k; exact g.hole (i,k) x y
  exact eq ▸ ⟨s,hc⟩

end BSD.P4.Context.Covers
end

/-! ## Compose -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum Filter Tune
variable {d : Drum C.R (Cab k)} {A : Artist h d}
variable {w w' : I × Cab k → Wrd ↥s} {n m : NT u s}

namespace Artist
variable (A)

lemma onPlaten (u : I → ℝ) (w : I × Cab k → Wrd ↥s) :
    ∃ θ : Theta (h.pulse u d) (h.platen u w []),
      ∀ n (x : h.Token u w [] n), h.Hall w n → Record A x (θ.act x.display) := by
  by_cases e : (h.wx u).Valid w ∧ Still w
  · have t := (tokens_high e.1 e.2).and (hall_high e.1)
    choose a ha using fun n (p : h.Token u w [] n ∧ h.Hall w n) => record A p.1 p.2
    obtain ⟨θ,b⟩ := Theta.extend (platen_nil e.1) t (fun _ p => p.1.display)
      a (fun x y l => (ha _ x).inc (ha _ y) l)
    exact ⟨θ,fun n x l => b n ⟨x,l⟩ ▸ ha _ _⟩
  · exact ⟨0, fun _ x => (e ⟨x.valid,x.still⟩).elim⟩

def motion (u : I → ℝ) (w ps) : Theta (h.pulse u d) (h.platen u w ps) :=
  (A.onPlaten u w).choose.preSlot (h.tm u) ps

abbrev stamp {ps} (x : h.Token u w ps n) :
    (h.pulse u d).Hom x.obj x.obj :=
  (A.motion u w ps).act x.display

lemma nil (x : h.Token u w [] n) (m : h.Hall w n) :
    Record A x (A.stamp x) := by
  erw [stamp,motion,Theta.preSlot_nil]
  exact (A.onPlaten u w).choose_spec n x m

lemma proj {ps} (x : h.Token u w [] n) (y : h.Token u w ps n) :
    (h.pulse u d).Equivar (x.proj y) (A.stamp x) (A.stamp y) := by
  erw [stamp,stamp,motion,motion,Theta.preSlot_nil]
  exact (Theta.natural_preSlot _ _ y.cuts.exists_map).act x.display y.display

lemma track (hv : (h.wx u).Valid w) (sw : Still w)
    (g : h.Hatch u) (hc : h.CutsOK g.ps) (l : g.Live w n) :
    ∃ y : h.Token u w g.ps n, TrackSlot A g y (A.stamp y) := by
  obtain ⟨x,y,e⟩ := l.project hv sw hc
  exact ⟨y,(A.nil x l.top).track e (A.proj x y) (l.song A sw)⟩

lemma respects (g : h.Hatch u) (hc : h.CutsOK g.ps)
    (sw : Still w) (sw' : Still w') {f : ∀ i, WOp (w i) (w' i)}
    {t₀} (hf : (h.wx u).station.Has g.ps t₀ f)
    (sg : ∀ i, (f i).Single (g.gate.key i)) (mf : FixedMat f)
    {n₀} (le : t₀ ≤ (h.tm u).lin n₀) :
    (A.motion u w g.ps).Respects (A.motion u w' g.ps)
      (((h.wx u).station.eval g.ps t₀ f).trunc (h.tm u) le) := by
  apply Theta.respects_high (platen_pm ⟨hf.src.valid,hf.src.reg⟩)
    (platen_pm ⟨hf.tgt.valid,hf.tgt.reg⟩)
  filter_upwards [lives_high hf.src.valid hf.tgt.valid hc n₀] with n ⟨l,m⟩
  obtain ⟨x,p⟩ := A.track hf.src.valid sw g hc l
  obtain ⟨y,q⟩ := A.track hf.tgt.valid sw' g hc m
  exact ⟨_,_,x.display,y.display,p.eval q hf sg mf (Txn.fee_iff.mpr le le_rfl)⟩

lemma step (hv : (h.wx u).Valid w) (sw : Still w) (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.onStep r hr ((h.step r hr).txnToG (.clear _) hv (h.step_word ..))).Matches
      (stitch d h r hr) (A.motion u w []) (A.motion v _ []) := by
  apply Txn.matches_high
    (platen_nil (h.step_word r hr w ▸ (h.step r hr).valid hv)) (rays_reindexNT s r hr)
  filter_upwards [tokens_high hv sw,hall_high hv] with n x p
  refine ⟨_,_,x.display,(x.pull r hr).display,?_⟩
  erw [Txn.trunc_repIso]
  exact Record.step r hr (A.nil x p) (A.nil (x.pull r hr) (hall_step p r hr))

lemma exists_score {p : d.pedal} (hp : A.Founded p) {c : d.Listener G} (q : d.Rings c p) :
    Nonempty (Score h) := by
  refine ⟨{
    d := d
    p := p
    ear := c
    rings := q
    theta := A.motion
    theta_π := by
      intro _ _ _ _ hc
      erw [motion,motion,Theta.preSlot_nil]
      exact Theta.natural_preSlot _ _ hc.exists_map
    theta_step_model := by
      intro _ _ _ _ r hr x y hx sx e
      have t := (h.step_word r hr x).symm.trans e
      cases t
      exact A.step hx sx r hr
    theta_eval := by
      intro _ _ _ _ a ha ps e hc sx sy _ _ hf sg mf _ le
      subst ps
      exact A.respects ⟨a,ha⟩ hc sx sy hf sg mf le
    entry := fun u => Record.entry hp (A.nil (h.heart u) (h.heart_hall u))
  }⟩

end Artist

theorem score (h : C.Covers G s) : Nonempty (Score h) := by
  obtain ⟨_,A,_,_,p,m⟩ := h.artist
  exact A.exists_score p m

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
