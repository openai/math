module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Transversal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MLBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.CubeOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Feed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps

/-!
# Acoustic tokens: propagation and spending

The token is witnessed by an activated **padded** observation (`w`).
Its debit measures the loss in heating the pad back out. These witnesses
propagate through precision extensions and added independent shifts
(despite no bound on the size of `w`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

open Arena (debit)

variable {A B C : Lab finiteKit}

private abbrev flip (A B C : Lab finiteKit) : Gate ((A.prod B).prod C) ((A.prod C).prod B) :=
  (Gate.assoc ..).trans (((Gate.refl _).prod (.swap ..)).trans (.symm (.assoc ..)))

private lemma swap_mix {G : Geo finiteKit} (x : State G A) (y : State G B) (z : State G C) :
    push (flip A B C) ((x ⊗ₑ y) ⊗ₑ z) = (x ⊗ₑ z) ⊗ₑ y := by
  rw [flip,push_trans,push_assoc,push_trans,push_prod,push_refl,push_swap,push_assoc_symm]

private lemma flip_debit {G : Geo finiteKit} (x : State G ((A.prod B).prod C)) :
    debit (push (flip A B C) x) = -entropy ((Piece.snd ..).comp (.fst ..)) x :=
  congrArg Neg.neg (entropy_push_of _ _ _ (fun _ _ => Iff.rfl) _)

private lemma flip_debit_add [Duets] {G : Geo finiteKit} {x : State G ((A.prod B).prod C)}
    {y : State G (A.prod B)} {t : ℝ} (h : tap x t = y ⊗ₑ anchor G C t) :
    debit (push (flip A B C) x) ≤ debit y :=
  (flip_debit x).trans_le (neg_le_neg (entropy_le_after h _))

private lemma flip_debit_tens {G : Geo finiteKit} (x : State G (A.prod B)) (z : State G C) :
    debit (push (flip A B C) (x ⊗ₑ z)) = debit x := by
  rw [flip_debit, entropy_comp_fst]

private lemma flip_dist {G : Geo finiteKit} (x : State G (A.prod B)) (y : State G A)
    (z : State G C) (t : ℝ) :
    dist (tap (push (flip A B C) (x ⊗ₑ z)) t) ((y ⊗ₑ z) ⊗ₑ anchor G B t)
      = dist (tap x t) (y ⊗ₑ anchor G B t) := by
  unfold tap
  rw [← push_heat _ ((Piece.snd ..).comp (.fst ..)) _ (fun _ _ => Iff.rfl), heat_comp_fst,
    ← swap_mix y (anchor G B t) z, dist_push,dist_tens_tens_right]

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {s : Scene ι E κ} {z : Watch s.Λ A}

  {G : Geo finiteKit} {P : PlaceTower} {p : Nat.Primes} {v : AbovePrime E p}
  {M : PhysicalModel p G} {w t δ : ℝ}

lemma Scene.Spoken.push {x : State G A} {z' : Watch s.Λ B} (h : s.Spoken P v M z t x)
    (e : Gate A B) (he : ∀ a, z'.read (e a) = z.read a) :
    s.Spoken P v M z' t (push e x) :=
  let ⟨_,hb,hx⟩ := h
  ⟨_,hb,hx.push e fun a => congrArg (Watch.localDigit ..) (he a)⟩

lemma Booth.spoken_add [Studio] (k : Booth s P v M w)
    {x : State G A} (h : s.Spoken P v M z t x)
    (w' : Watch s.Λ B) (ht : 0 ≤ t) :
    ∃ y, s.Spoken P v M (z.join w') t y ∧ tap y t = x ⊗ₑ anchor G B t := by
  obtain ⟨b,hb,hx⟩ := h
  have plus : Plus (s.env b).lab (z.view b) ((z.join w').view b) :=
    ⟨w'.view b,fun _ _ => Watch.join_view ..⟩
  have := k.split
  have := k.control
  obtain ⟨y,hyp⟩ := k.spoken ht ⟨b,hb,(plus.borrow _).struck (low_listen _ (k.low ht hb)) (hx.struck ht)⟩
  exact ⟨_,hyp, (Heard.cash (k.through_heard ht hb hyp) plus (k.low ht hb) ht hx).2⟩

namespace Scene.Token

lemma join [Studio] (h : s.Token P v M z t δ) (k : Booth s P v M w)
    (w' : Watch s.Λ B) (ht : 0 ≤ t) :
    s.Token P v M (z.join w') t δ := by
  obtain ⟨C,u,x,hx,d⟩ := h
  obtain ⟨y,hy,r⟩ := k.spoken_add hx w' ht
  exact ⟨_,u,_,hy.push (flip A C B) (fun _ => add_right_comm ..),
    (flip_debit_add r).trans d⟩

lemma rewire (h : s.Token P v M z t δ) {z' : Watch s.Λ B}
    (e : Gate A B) (he : ∀ a, z'.read (e a) = z.read a) :
    s.Token P v M z' t δ := by
  obtain ⟨C,u,x,hx,d⟩ := h
  refine ⟨_,u,_,hx.push (e.prod (.refl _)) (fun _ => congrArg₂ (·+·) (he _) rfl),?_⟩
  rwa [entropy_push_of _ (.snd ..) _ (fun _ _ => Iff.rfl)]

lemma join' [Studio] (h : s.Token P v M z t δ) (k : Booth s P v M w)
    (w' : Watch s.Λ B) (ht : 0 ≤ t) :
    s.Token P v M (w'.join z) t δ :=
  (h.join k w' ht).rewire (.swap ..) fun _ => add_comm ..

end Scene.Token

variable {Λ Λ' : Period ι}

def Watch.map (f : Λ.rat →+ Λ'.rat) (z : Watch Λ A) : Watch Λ' A := ⟨f ∘ z.read⟩

lemma Scene.Token.zoom {s' : Scene ι E κ} (h : s.Token P v M z t δ)
    {f : s.Λ.rat →+ s'.Λ.rat} {r : Watch s'.Λ B}
    (law : ∀ {A : Lab finiteKit} {z : Watch s.Λ A} {x}, s.Spoken P v M z t x →
      s'.Spoken P v M ((z.map f).join r) t (x ⊗ₑ anchor G B t)) :
    s'.Token P v M ((z.map f).join r) t δ := by
  obtain ⟨C,u,x,hx,d⟩ := h
  refine ⟨_,u.map f,_,(law hx).push (flip A C B) (fun _ => ?_), (flip_debit_tens ..).trans_le d⟩
  exact (add_right_comm ..).trans (congrArg₂ _ (map_add ..).symm rfl)

namespace Arena

variable {D : Arena E} [D.Good] [Studio] {j : Post E} {x : State D.gen A}

lemma Ticket.spoken (h : D.Ticket s z x) (hz : s.Fed z) (k : D.Seats s)
    (g : s.Good j.2) (ht : 0 < t) {u : State (D.loc j) A}
    (l : D.Says s j z t u) :
    D.send j t x = u :=
  (D.booth j g).unique ht.le (h.says hz k j g ht (l.rings ht.le)) l

lemma Ticket.err (h : D.Ticket s z x) (hz : s.Fed z) (k : D.Seats s)
    (g : s.Good j.2) (ht : 0 < t)
    {r : Watch s.Λ B} {u} (l : D.Says s j (z.join r) t u)
    (le : debit u ≤ δ * t) :
    dist (tap u t) (D.send j t x ⊗ₑ anchor (D.loc j) B t) ≤ √(2 * δ) * t := by
  have f := hz.mono (z.grows_join r)
  obtain ⟨y,q⟩ := k _ f
  have e := (h.returns hz q).error j ht.le
  rw [q.spoken f k g ht l] at e
  refine e.trans ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left le (by positivity))).trans_eq ?_)
  rw [mul_mul_mul_comm, ← sq, sqrt_mul' _ (sq_nonneg _),sqrt_sq ht.le]

lemma Ticket.echo (h : D.Ticket s z x) (hz : s.Fed z) (k : D.Seats s)
    (g : s.Good j.2) (ht : 0 < t) (tok : D.Token s j z t δ)
    {Z : Sheet ι κ} {x' : State D.gen A} (h' : D.Ticket (s.change Z) z x')
    (hz' : (s.change Z).Fed z) (k' : D.Seats (s.change Z))
    (pass : ∀ {A : Lab finiteKit} {z : Watch s.Λ A} {u}, D.Says s j z t u →
      D.Says (s.change Z) j z t u) :
    dist (D.send j t x) (D.send j t x') ≤ 2 * (√(2 * δ) * t) := by
  obtain ⟨B,_,_,l,d⟩ := tok
  have g' : (s.change Z).Good j.2 := ⟨g.unram,g.splits⟩
  have e := (dist_triangle_left _ _ _).trans
    (add_le_add (h.err hz k g ht l d) (h'.err hz' k' g' ht (pass l) d))
  rwa [dist_tens_tens_right, ← two_mul] at e

private lemma unpaid [Control G] [Split G]
    {X : ALab finiteKit} {a : State G X.lab} {p : (A.prod C).prod B → X} {q : A.prod B → X}
    (plus : Plus X q (p ∘ (flip A C B).symm))
    (low : LowAll a 0) (ht : 0 < t)
    {x : State G A} {y : State G (A.prod C)} {b : State G B}
    (hear : Heard X p t a (y ⊗ₑ b))
    (err : dist (tap y t) (x ⊗ₑ anchor G C t) ≤ √(2 * δ) * t) (le : debit y ≤ δ * t) :
    miss X q t a (x ⊗ₑ b) ≤ 2 * (√(2 * δ) * t) := by
  refine ((hear.push (flip A C B) (fun u => by simp)).indebted plus low ht.le _).trans ?_
  rw [flip_dist,two_mul (_ * t)]
  refine add_le_add ?_ err
  rw [← debit,flip_debit_tens]
  refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left le (by positivity))).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, sqrt_mul' _ (sq_nonneg _),sqrt_sq ht.le]

lemma Ticket.spend (h : D.Ticket s z x) (hz : s.Fed z) (k : D.Seats s)
    (g : s.Good j.2) (ht : 0 < t) (tok : D.Token s j z t δ)
    {X : ALab finiteKit} {a : State (D.loc j) X.lab}
    (low : LowAll a 0) (f : s.Λ.rat →+ X) (r : B → X)
    (law : ∀ {A : Lab finiteKit} {w : Watch s.Λ A} {y}, D.Says s j w t y →
      Heard X (fun u : A.prod B => f (w.read u.1) + r u.2) t a
        (y ⊗ₑ anchor (D.loc j) B t)) :
    miss X (fun u : A.prod B => f (z.read u.1) + r u.2) t a
      (D.send j t x ⊗ₑ anchor (D.loc j) B t) ≤ 2 * (√(2 * δ) * t) := by
  obtain ⟨C,w,_,l,d⟩ := tok
  refine unpaid ?_ low ht (law l) (h.err hz k g ht l d) d
  refine ⟨fun c => f (w.read c),fun u c => ?_⟩
  change f (z.read u.1 + w.read c) + _ = _
  rw [map_add, add_right_comm]
  rfl

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Masking high scenes through a local precision refinement
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

open Compression

namespace Arena

variable {D : Arena E} {j : Post E} {t δ R : ℝ}

lemma Mask.mono (h : D.Mask s j t R δ) {R'} (le : R ≤ R') : D.Mask s j t R' δ :=
  let ⟨_,_,b,g⟩ := h
  ⟨_,_,b.mono le,g⟩

end Arena

variable {Λ : Period ι} {L : V ι ≃ₗ[ℝ] V ι}

lemma small_reps {J K : ML ι Unit} [IsML J] [IsML K]
    {m : ℝ} (net : Λ.Net m) (bound : ∀ x, ‖L x‖ ≤ 2 * ‖x‖)
    (e : J = Λ.ml.push L (.refl _)) (le : J ≤ K) :
    ∃ (B : Lab finiteKit) (r : B → G ι Unit),
      Transversal J K r ∧ ∀ b, ‖(r b).1‖ ≤ 2 * m := by
  have : Finite (Classes J K) := IsML.finite_quotient le
  choose y hy h using fun x : Classes J K => net (L.symm x.rep.1)
  let s := fun x => move L (.refl Unit) (Λ.phys (y x), ())
  refine ⟨.ofFinite (Classes J K), fun x => x.rep - s x,
    (Classes.transversal le).congr fun x => ?_,fun x => ?_⟩
  · have : s x ∈ J := by
      rw [e, ML.move_mem_push, Λ.mem_ml_phys]
      exact hy x
    rw [Cong.iff, sub_right_comm, sub_self, zero_sub]
    exact J.neg_mem this
  · change ‖x.rep.1 - L (Λ.phys (y x))‖ ≤ _
    rw [← L.apply_symm_apply x.rep.1, ← map_sub]
    exact (bound _).trans (by rw [← dist_eq_norm_sub]; gcongr; exact h x)

namespace Watch

omit [Fintype κ]

variable {p : Nat.Primes} (z : Watch s.Λ A) (b : GL ι ℚ_[p.val])
  (L : V ι ≃ₗ[ℝ] V ι)

abbrev moved (z : Watch Λ A) (L : V ι ≃ₗ[ℝ] V ι) (a : A) :=
  move L (.refl Unit) (z.phys a, ())

lemma moved_mem (a : A) :
    z.moved L a ∈ ((s.env b).dest.push L (.refl Unit)).J := by
  rw [Mark.push_J,moved,ML.move_mem_push,s.env_J]
  exact z.message_mem a

lemma q_moved :
    ((s.env b).dest.push L (.refl Unit)).catalyst.q ∘ z.moved L = z.view b := by
  rw [view_eq]
  funext a
  simp only [Function.comp_apply]
  rw [Mark.catalyst_q _ _ (z.moved_mem ..), Mark.catalyst_q _ _ (by rw [s.env_J]; exact z.message_mem _)]
  apply congrArg (s.env b).dest.digit
  exact Subtype.ext ((move L (.refl Unit)).symm_apply_apply _)

end Watch

private lemma rat_move {Λ' : Period ι} (le : Λ.ml.push L (.refl _) ≤ Λ'.ml) :
    ∃ f : Λ.rat →+ Λ'.rat, ∀ x, Λ'.phys (f x) = L (Λ.phys x) := by
  let e : Λ.rat →+ Λ'.ml :=
    (AddSubgroup.inclusion le).comp
      ((ML.moveEquiv _ _ _).toAddMonoidHom.comp Λ.coords.symm.toAddMonoidHom)
  exact ⟨Λ'.coords.toAddMonoidHom.comp e,fun x => Λ'.phys_coords (e x)⟩

namespace Arena

variable [Studio] {D : Arena E} [D.Good] {j : Post E} {t : ℝ}
  {l h : Scene ι E κ} {a b : GL ι ℚ_[j.1.val]} {B : Lab finiteKit}

private abbrev back (L : V ι ≃ₗ[ℝ] V ι) (l : Scene ι E κ)
    {p : Nat.Primes} (a : GL ι ℚ_[p.val]) :=
  (l.env a).dest.push L (.refl Unit)

private abbrev shot (D : Arena E) (l : Scene ι E κ) (j : Post E)
    (a : GL ι ℚ_[j.1.val]) (t : ℝ) :=
  l.digit D.P j.2 (D.meter j) a t

private lemma expand
    (gt : l.Good j.2) (ht : 0 ≤ t) (ha : l.through D.P j.2 a t)
    (hb : h.through D.P j.2 b t)
    {f : l.Λ.rat →+ h.Λ.rat} (ef : ∀ x, h.Λ.phys (f x) = L (l.Λ.phys x))
    (r : Watch h.Λ B)
    (amp : Amplifies (back L l a) (h.env b).dest.catalyst r.message t
      (shot D l j a t) (shot D h j b t))
    {z : Watch l.Λ A} {x} (lo : D.Says l j z t x) :
    D.Says h j ((z.map f).join r) t (x ⊗ₑ anchor (D.loc j) B t) := by
  refine ⟨_,hb,?_⟩
  unfold Scene.plays
  rw [Watch.view_eq]
  have e : ((z.map f).join r).message = fun u => z.moved L u.1 + r.message u.2 := by
    funext u
    refine Prod.ext ?_ rfl
    exact (Watch.join_phys ..).trans (congrArg (· + _) (ef (z.read u.1)))
  rw [e]
  apply amp (z.moved_mem a L)
  unfold back
  erw [z.q_moved a L]
  exact (D.booth _ gt).through_heard ht ha lo

lemma Rise.mask (rise : D.Rise l h j t L) (ht : 0 ≤ t) {m δ : ℝ}
    (net : l.Λ.Net m) (bound : ∀ x, ‖L x‖ ≤ 2 * ‖x‖)
    (mask : D.Mask l j t m δ) : D.Mask h j t (4 * m) δ := by
  obtain ⟨gl,gh,a,b,ha,hb,refi⟩ := rise
  have bl := D.booth j gl
  have bh := D.booth j gh
  have vl : (back L l a).Valid := (bl.play.valid _).push ..
  have vh := bh.play.valid (h.env b)
  have il := vl.lattice
  have ih := vh.lattice
  have el : (back L l a).J = l.Λ.ml.push L (.refl _) := by rw [back,Mark.push_J,l.env_J]
  have eh := h.env_J b
  obtain ⟨f,ef⟩ := rat_move (Λ' := h.Λ) (Λ := l.Λ) (L := L)
    (by rw [← el,← eh]; exact refi.le)
  obtain ⟨B,p,tr,bd⟩ := small_reps net bound el refi.le
  choose q qm qe using fun i =>
    h.Λ.mem_ml.mp (show p i ∈ h.Λ.ml by rw [← eh]; exact tr.mem _)
  let r : Watch h.Λ B := ⟨fun i => ⟨q i,qm i⟩⟩
  have eq : r.message = p := funext fun i => Prod.ext (qe i) rfl
  rw [← eq] at tr bd
  obtain ⟨A,z,bz,tok⟩ := mask
  have bz' : (z.map f).Bound (2*m) := fun i => (congrArg _ (ef _)).trans_le
    ((bound _).trans (mul_le_mul_of_nonneg_left (bz i) (by norm_num)))
  exact ⟨_,_,(bz'.join (z' := r) bd).mono (by linarith),
    tok.zoom (expand gl ht ha hb ef r (amplifies vh (bh.caps ht hb) refi tr))⟩

end Arena

namespace Arena

variable {D : Arena E} {m C : ℝ}

lemma kits (h : D.Installed) {F : Set (Scene ι E κ)} (hf : Fleet F) :
    ∃ m ≥ 1, ∃ C ≥ 1, ∀ s ∈ F, D.Kit s m C := by
  obtain ⟨M,fit⟩ := hf.fit
  obtain ⟨C,c,crew⟩ := h.uniform hf.finite κ
  let m := max 1 (M + (Fintype.card Gal(E/ℚ) : ℝ)^2 * M)
  have one : 1 ≤ m := le_max_left ..
  refine ⟨_,one,C,c,fun s hs => ?_⟩
  have f := fit s hs
  have := f.one_le
  have le : M ≤ m := (le_add_of_nonneg_right (by positivity)).trans (le_max_right ..)
  have net {Λ : Period ι} (n : Λ.Net M) : Λ.Net m :=
    fun x => let ⟨_,a,b⟩ := n x; ⟨_,a,b.trans le⟩
  obtain ⟨_,_,w,hz⟩ := f.wide (onto s.Λ)
  refine ⟨one,net f.net,⟨_,_,w,hz.mono (le_max_right ..)⟩,fun _ t ht g =>
    (f.size ht g).mono (by gcongr),?_,c,crew s ⟨_,hs,rfl⟩⟩
  obtain ⟨p,v,_,g,_,l,n⟩ := f.monitors 1 1
  have : s.recolor 1 = s := by
    simp [Scene.recolor, Scene.change, Sheet.recolor]
  rw [this] at l
  exact ⟨⟨p,v⟩,g,_,l.screen zero_le_one,net n⟩

lemma Acoustic.corner (h : D.Acoustic) (fed : s.Fed z) {δ : ℝ} (hd : 0 < δ) :
    ∃ K ≥ 1, ∀ H ≥ (0 : ℝ), ∀ {x J C b},
        1 ≤ C → (s.translate x).Before b → D.Crew (s.translate x) J C →
        D.Echoes (s.translate x) z δ H (K * C * (H+1) * exp b) := by
  obtain ⟨K,o,g⟩ := h fed hd 0
  refine ⟨K,o,fun H hH x _ _ _ c b p => ?_⟩
  have := g H hH c b p
  unfold Scene.cube Scene.translate at this
  rw [roll_zero,Sheet.translate_zero] at this
  exact this

lemma before (s : Scene ι E κ) : ∃ b, s.Before b :=
  let ⟨_,h⟩ := (Set.finite_range s.S.hi).bddAbove
  ⟨_,fun i => h ⟨i,rfl⟩⟩

open Digit

lemma Kit.masks (k : D.Kit s m C) (h : D.Acoustic) {δ : ℝ} (hd : 0 < δ) :
    ∃ A ≥ 0, ∀ H ≥ (0 : ℝ), Almost (A * (H+1))
      fun j t => s.Good j.2 → logP j.1.val ≤ H → D.Mask s j t m δ := by
  obtain ⟨_,z,w,hz⟩ := k.feeder
  obtain ⟨K,o,g⟩ := h.corner (w.fed.lower zero_le_one) hd
  obtain ⟨b,bf⟩ := before s
  have c := k.price
  refine ⟨K * C * exp b, by positivity,fun H hH => ?_⟩
  specialize @g H hH 0 Finset.univ C b c
  unfold Scene.translate at g
  rw [Sheet.translate_zero] at g
  rw [mul_right_comm _ (exp b)]
  exact Almost.mp (g bf k.crew) fun _ _ _ p g l => ⟨_,z,hz,p g l⟩

open _root_.Filter in
lemma Kit.eventually_mask (k : D.Kit s m C) (h : D.Acoustic)
    {δ : ℝ} (hd : 0 < δ) {j : Post E} (g : s.Good j.2) :
    ∀ᶠ t in atTop, D.Mask s j t m δ :=
  let ⟨_,_,g'⟩ := k.masks h hd
  ((g' _ (logP_pos _).le).eventually j).mono fun _ p => p g le_rfl

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
