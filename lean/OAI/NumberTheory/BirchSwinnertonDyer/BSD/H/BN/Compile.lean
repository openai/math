module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Archive

/-!
# The word compiler
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World Plug

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z} {D : Type}

def OnAir (w : World v) (c : ι → Base) (r : Feed v D) : Prop :=
  ∀ x, Bounded w c (beam (v := v) r x)

lemma OnAir.mono {w s : World v} {c} {r : Feed v D} (h : OnAir w c r) (l : w ≤ s) :
    OnAir s c r :=
  fun x => (h x).mono l

def mark (off : ι → ℕ) (m : ℕ) (i : ι) := off i + m

lemma mark_mono {m n : ℕ} {off : ι → ℕ} (l : m ≤ n) (i) : mark off m i ≤ mark off n i :=
  Nat.add_le_add_left l _

def Computes (a : Archive K D) (x : Wire K D) (t : TestWord K D) (m n : ℕ) : Prop :=
  ∀ {ι : Type} {z : Zoom ι} {v : View K z} {w : World v} {c} {r : Feed v D},
    OnAir w c r → ∀ {off}, Trim (mark off m) w →
    Bill w (a.mount (.center c r off)) (a.base z) ∧
    Toll w (a.mount (.center c r off)) (a.base z) 0 ∧
    Trim (mark off n) (a.mount (.center c r off) ++ w) ∧
    Low (mark off n) ((center (v := v) c r off).play x) ∧
    Render (a.mount (.center c r off) ++ w) c (beam r) t ((center c r off).play x)

def ComputesWord (t : TestWord K D) : Prop :=
  ∀ m, ∃ n, m ≤ n ∧ ∃ a x, Computes a x t m n

namespace ComputesWord

variable {t s : TestWord K D}

lemma input (x : D → K)
    (h : ∀ {ι : Type} {z : Zoom ι} {v : View K z} {w : World v} {c} {r : Feed v D},
      Render w c (beam r) t (beam r x)) :
    ComputesWord t := by
  refine fun _ => ⟨_,le_rfl,.empty,fun _ => Signal.C x,?_⟩
  intro _ _ _ _ _ _ _ _ k
  rw [Archive.mount_empty, Archive.base_empty, bot_append, play_C]
  exact ⟨.free _ _, .of_le bot_le, k, Colors.beam _ _, h⟩

lemma atom (x : D → K) : ComputesWord (.atom x) := input x (.atom x)

lemma scalar (x : K) : ComputesWord (.const (α := D → K) x) := by
  refine input (algebraMap K (D → K) x) ?_
  intro _ _ _ _ _ _
  rw [AlgHom.commutes]
  exact .scalar _

lemma add (h : ComputesWord t) (k : ComputesWord s) : ComputesWord (.add t s) := by
  intro m
  obtain ⟨_,l,A,x,u⟩ := h m
  obtain ⟨_,l',B,y,v⟩ := k _
  refine ⟨_,l.trans l',B ++ A, x + y, ?_⟩
  intro _ _ _ _ _ _ ok _ c
  obtain ⟨b,f,t,p,r⟩ := u ok c
  obtain ⟨b',f',t',p',r'⟩ := v (ok.mono right) t
  rw [Archive.mount_append,Archive.base_append,map_add,assoc]
  exact ⟨b'.before b, f'.both_free f, t',
    (p.mono (mark_mono l')).add p', (r.mono right).add r'⟩

lemma mul (h : ComputesWord t) (k : ComputesWord s) : ComputesWord (.mul t s) := by
  intro m
  obtain ⟨_,l,A,x,u⟩ := h m
  obtain ⟨_,l',B,y,v⟩ := k _
  refine ⟨_,l.trans l',B ++ A, x * y, ?_⟩
  intro _ _ _ _ _ _ ok _ c
  obtain ⟨b,f,t,p,r⟩ := u ok c
  obtain ⟨b',f',t',p',r'⟩ := v (ok.mono right) t
  rw [Archive.mount_append,Archive.base_append,map_mul,assoc]
  exact ⟨b'.before b, f'.both_free f, t',
    (p.mono (mark_mono l')).mul p', (r.mono right).mul r'⟩

lemma of_render (h : ComputesWord t)
    (k : ∀ {ι : Type} {z : Zoom ι} {v : View K z} {w : World v} {c u y},
      Render w c u t y → Render w c u s y) :
    ComputesWord s := by
  intro m
  obtain ⟨_,l,a,x,u⟩ := h m
  refine ⟨_,l,a,x,?_⟩
  intro _ _ _ _ _ _ ok _ c
  obtain ⟨b,f,t,p,r⟩ := u ok c
  exact ⟨b,f,t,p,k r⟩

lemma split (h : ComputesWord t) (P : Page) {U} (s : Splitter U) :
    ComputesWord (.proj P U t) := by
  intro m
  obtain ⟨n,l,a,x,k⟩ := h m
  let r (t : Temp) (i : Unit) : Row := ((s.m t).loc P.place i,n)
  let b : Archive K D :=
    ⟨fun t => (s.m t).taps P.place (r t) (x t), fun t => (s.m t).base t⟩
  let y : Wire K D := fun t => Signal.X (r t ())
  refine ⟨n+1,l.trans (Nat.le_succ _), b ++ a, splitOut s.flag x y, ?_⟩
  intro ι z v w c p ok off hw
  obtain ⟨bill,toll,tr,lo,ren⟩ := k ok hw
  have bd := ren.bounded (ok.mono right)
  let e : Plug v D := center c p off
  let u (i : ι) := e.row i ∘ r (z.t i)
  let j := s.job c P (e.play x)
  have ee i : e.f i ∘ P.place = place c P i :=
    funext fun _ => (P.place_add_ofBase _ _).symm
  have hl i t : loc (u i t) = (s.m (z.t i)).loc (place c P i) t := by
    rw [← ee]; rfl
  have fit := j.fits tr lo (u := u) (fun _ _ _ _ => rfl) hl (fun _ _ => le_rfl)
  have bm : b.mount e = j.taps u := by
    refine World.ext (funext fun i => (e.tape_mask ..).trans ?_)
    rw [ee]; rfl
  have play : e.play (splitOut s.flag x y) =
      splitOut s.flag (e.play x) (rowX v (fun i => u i ())) := by
    have : e.play y = rowX v (fun i => u i ()) := e.play_X _
    cases s.flag <;> simp [splitOut,this]
  have succ := mark_mono (off := off) (Nat.le_succ n)
  have uu i t : (u i t).2 < mark off (n+1) i := Nat.lt_succ_self _
  have row : Low (mark off (n+1)) (rowX v (fun i => u i ())) :=
    Colors.row fun i => uu i ()
  rw [Archive.mount_append,Archive.base_append,bm,play,assoc]
  refine ⟨(fit.bill s.proper_job).before bill,
    (s.upper bd u fit).both_free toll,
    (Colors.job j (lo.mono succ) uu).append (tr.mono succ), ?_,
    (ren.mono right).proj ((s.piece u (.of_forall hl) ?_).part)⟩
  · cases s.flag
    exacts [row.neg,(lo.mono succ).add row]
  · exact World.le.mp (left (w := j.taps u))

lemma proj (h : ComputesWord t) (P : Page) (U : Cell) :
    ComputesWord (.proj P U t) := by
  induction U using Cell.induction_on with
  | top =>
    exact h.of_render fun r => r.proj Patch.top
  | inf_cut _ d _ l ih =>
    obtain ⟨s⟩ := splitter d l
    refine (ih.split P s).of_render ?_
    intro _ _ _ _ _ _ _
    simp only [Render]
    rintro ⟨_,⟨_,r,f⟩,g⟩
    exact ⟨_,r,f.inf g⟩

lemma all (t : TestWord K D) : ComputesWord t := by
  induction t with
  | const => exact scalar _
  | atom => exact atom _
  | add _ _ x y => exact x.add y
  | mul _ _ x y => exact x.mul y
  | proj _ _ _ x => exact x.proj _ _

end ComputesWord

structure Device (t : TestWord K D) where
  a : Archive K D
  x : Wire K D
  runs {ι : Type} {z : Zoom ι} {v : View K z} {w : World v} {c} {r : Feed v D}
      (ok : OnAir w c r) {off} (hw : Trim off w) :
    Bill w (a.mount (.center c r off)) (a.base z) ∧
    Toll w (a.mount (.center c r off)) (a.base z) 0 ∧
    Render (a.mount (.center c r off) ++ w) c (beam r) t ((center c r off).play x)

lemma device_exists (t : TestWord K D) : Nonempty (Device t) := by
  obtain ⟨_,_,a,x,h⟩ := ComputesWord.all t 0
  refine ⟨⟨a,x,?_⟩⟩
  intro _ _ _ _ _ _ ok _ hw
  obtain ⟨b,f,_,_,r⟩ := h ok hw
  exact ⟨b,f,r⟩

def device (t : TestWord K D) := Classical.choice (device_exists t)

/-- A word bound at a physical world, on all its extensions. -/
def Pin (w : World v) (c : ι → Base) (r : Feed v D) (t : TestWord K D) (b : ℝ) : Prop :=
  ∀ s, w ≤ s → ∀ x, Render s c (beam r) t x → Val s c b x

namespace Device

variable {t : TestWord K D} {c : ι → Base} {r : Feed v D} {w : World v} {off : ι → ℕ}
variable (d : Device t)

def probe (b : ℝ) : Archive K D := Archive.tap d.x b ++ d.a

lemma interp (t : Temp) {u a b c : ℝ} (e : c = (1-u)*a + u*b) :
    Factor.Interp u ((d.probe a).factor t) ((d.probe b).factor t) ((d.probe c).factor t) := by
  refine .mul (Bose.fac_interp _ ?_ (fun _ _ => .refl ..)) ?_
  · exact Zip3.cons ⟨rfl,rfl,.refl ..,e⟩ (Zip3.of_refl fun _ _ => .refl ..)
  · apply Factor.Interp.refl

lemma bill (ok : OnAir w c r) (tr : Trim off w) (b : ℝ) :
    Bill w ((d.probe b).mount (.center c r off)) ((d.probe b).base z) := by
  rw [probe, Archive.mount_append, Archive.base_append, Archive.base_tap]
  exact Bill.before (.free _ _) (d.runs ok tr).1

lemma toll (ok : OnAir w c r) (tr : Trim off w) {b h}
    (k : ∀ s, w ≤ s → ∀ x, Render s c (beam r) t x →
      Toll s (tap x fun i => (locs c i,b)) 0 h) :
    Toll w ((d.probe b).mount (.center c r off)) ((d.probe b).base z) h := by
  obtain ⟨_,f,p⟩ := d.runs ok tr
  rw [probe, Archive.mount_append, Archive.mount_tap, Archive.base_append, Archive.base_tap]
  simpa using (k _ right _ p).before f

lemma toll_pin (ok : OnAir w c r) (tr : Trim off w) {a b}
    (h : Pin w c r t b) (l : a < b) :
    Toll w ((d.probe a).mount (.center c r off)) ((d.probe a).base z) 0 :=
  d.toll ok tr fun s e x p => Free.toll (h s e x p a l)

lemma pin (ok : OnAir w c r) (tr : Trim off w) (b) :
    Pin ((d.probe b).mount (.center c r off) ++ w) c r t b := by
  obtain ⟨_,_,p⟩ := d.runs ok tr
  rw [probe,Archive.mount_append,Archive.mount_tap,assoc]
  intro s le x q
  exact ((p.mono (right.trans le)).like q (ok.mono (right.trans (right.trans le)))).val
    (Cheap.val (Free.of_le (left.trans le)))

lemma pin_of_toll (ok : OnAir w c r) {b : ℝ}
    (h : ∀ a < b, ∀ s, w ≤ s → ∀ off, Trim off s →
      Toll s ((d.probe a).mount (.center c r off)) ((d.probe a).base z) 0) :
    Pin w c r t b := by
  intro s l x p a ha u k
  obtain ⟨q,hq,qb⟩ := exists_between ha
  obtain ⟨off,fresh⟩ := Colors.exists_colors ((tap x fun i => (locs c i,a)) ++ u).finite
  have tr := (trim_append.mp fresh).2
  have m := ok.mono (l.trans k)
  have ch := d.pin m tr q _ le_rfl x (p.mono (k.trans right)) a hq
  exact (Free.toll ch).peel (h q qb u (l.trans k) off tr)
    (d.bill (m.mono right) fresh q)

end Device

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
