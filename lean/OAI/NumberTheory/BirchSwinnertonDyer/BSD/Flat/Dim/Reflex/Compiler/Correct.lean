module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler.Compiler

/-!
Correctness of the compiled evaluation (given capacity conditions).
A plate assignment produces a tuple of row choices and then a unique
legal cable assignment; conversely from any legal evaluation we can read off
a plate assignment producing those rows. Uses both source-pin properties
and variable agreement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler

open Function Plate Fintype
open scoped Classical
set_option synthInstance.maxSize 8192

variable {p : Params} {A V : Type} [Fintype A]

structure Case (m : BoardPlate p A V) (y : p.Assign) where
  fields : Fields p
  ok : m.Valid
  sound : Sound m y
  pal : Palette p (Name p V)
  lit : p.Lits
  tape : p.Tape
  rails : p.Rails

namespace Case

variable {m : BoardPlate p A V} {y : p.Assign}
variable (c : Case m y)

abbrev pins := p.pins (p.staticVal y c.lit c.tape c.rails)
abbrev jacks' := jacks (reroute m y) c.lit c.tape c.rails

abbrev sheets (r : Choices (layout m y)) := content _ r c.jacks'

abbrev legal (r : Choices (layout m y)) :=
  Legal (paint m y c.pal) (patch m y c.pal) (c.sheets r)

/-! ### Assignments into rows -/

def strip (x : m.Vars) : Ref p V → Strip p
  | none => Strip.empty p
  | some (.inl v) => (x v).1
  | some (.inr i) => Strip.ofPin (c.pins i)

variable (x : m.Vars)

abbrev deck (s : Place p) (i) := c.strip x (refAt m y s i)


def encode : Choices (layout m y) :=
  fun s ↦ ⟨c.deck x s, by
    constructor
    · intro i l
      unfold deck
      rcases refAt m y s i with _ | (v|j)
      · exact Nat.zero_le _
      · exact (x v).2.1 _
      · exact c.fields.pin
    · intro i
      rw [c.fields.layoutW c.ok]
      unfold deck
      rcases refAt m y s i with _ | (v|j)
      · simp [Strip.len,strip,Strip.empty,nilWord,width]
      · exact (Strip.total _).trans (x v).2.2
      · exact Strip.pin_total _
    · intro i l
      rw [layoutF]
      unfold deck
      rcases refAt m y s i with _ | (v|j) <;> intro h
      · cases h
      · cases h
      · rfl⟩

lemma inj : Injective c.encode := by
  intro x x' e
  funext v
  obtain ⟨s,i,t⟩ := c.sound.ref_v c.ok v
  have k : c.deck x s i = c.deck x' s i := congrArg (fun r ↦ (r s).val i) e
  rw [deck,deck,t] at k
  exact Subtype.ext k

lemma factor (lut : LUT p) {s a} (e : install m y s = some a) :
    (layout m y s).factor lut (c.deck x s) = m.factor lut c.pins x a := by
  have dx : c.deck x s = m.words c.pins x a := by
    funext i l
    simp only [deck,refAt,e,Option.bind_some,words]
    rcases m.ref a i with _|(_|_) <;> rfl
  rw [layout,e,dx]
  change (desc m a).factor lut _ = _
  have hb : (desc m a).2.1.val = m.header a := Nat.mod_eq_of_lt (c.ok.header a)

  have tb : (desc m a).total = m.total a :=
    funext fun i ↦ Nat.mod_eq_of_lt ((c.ok.total ..).trans_lt c.fields.stat)
  have sb : (desc m a).shift = m.shift a := by ext; simp [Desc.shift,desc]
  rw [Desc.factor,hb,tb,sb]
  rfl

lemma weight_eq (lut : LUT p) :
    weight lut _ (c.encode x) = ∏ a, m.factor lut c.pins x a := by
  choose i hi using c.sound.cover
  have inj : Injective i := by intro a b e; have := hi a; rw [e,hi] at this; cases this; rfl
  change (∏ s, (layout m y s).factor lut (c.deck x s)) = _
  symm
  apply Fintype.prod_of_injective i inj
  · intro s ns
    rw [layout]
    cases e : install m y s with
    | none => exact Desc.idle_factor ..
    | some a => exact (ns ⟨a,Alloc.get_unique _ _ (hi a) e⟩).elim
  · exact fun a ↦ (c.factor x lut (hi a)).symm


def val : Name p V → p.Packet
  | (t,.inl k) => Strip.widths (c.strip x (some t)) k
  | (t,.inr j) => Strip.block (c.strip x (some t)) j

abbrev value (o : Option (Name p V)) := o.elim (blank p) (c.val x)

lemma block (r : Ref p V) (j) (l : j < pages p (width m r)) :
    Strip.block (c.strip x r) j = c.value x ((live y r).map fun t ↦ (t,part j)) := by
  have sj : j < p.wordMax := l.trans_le
    ((ceilDiv_le_iff_le_mul (q_pos p)).mpr (c.fields.wide c.ok r))
  have agree t : c.val x (t,part j) = Strip.block (c.strip x (some t)) j := by
    simp [part,val,min_eq_left sj.le]
  rcases r with _|(v|i)
  · simp [width,pages_zero] at l
  · exact (agree _).symm
  · simp only [live]
    cases h : label y i none
    · have hz : c.pins i = 0 := pin_zero _ _ _ _ h
      rw [strip,hz]
      exact Strip.block_ofPin_zero _
    · exact (agree _).symm

lemma global_value (i) : c.sheets (c.encode x) i = c.value x (name m y i) := by
  rcases i with ⟨u,⟨j,w⟩|⟨s,r⟩⟩
  · change Strip.pinBlock (jacks _ _ _ _ _ _) w = _
    rw [reroute_jacks c.ok,name]
    cases source m y u j
    · exact Strip.block_ofPin_zero _
    · simp [value,val,part,Strip.pinBlock,min_eq_left (w.2.le.trans c.fields.pin)]
      rfl

  · change (layout m y (u,s)).pack (c.deck x (u,s)) r = _
    rw [name]
    rcases r with ⟨i,k⟩ | j
    · rw [Desc.pack,entry,layoutF]
      simp only [deck]
      rcases h : refAt m y (u,s) i with _|(_|_)
      · simp [pin,h]
        exact Strip.widths_empty _
      · simp [pin,h]; rfl
      · rfl
    · rw [Desc.pack,entry,entryData]
      cases e : locate (layout m y (u,s)).space j
      · rfl
      · apply c.block
        rename_i i
        rw [← c.fields.layoutW c.ok y (u,s) i]
        change _ < (layout m y (u,s)).space i
        have := (locate_some ..).mp e
        omega

lemma complete : ∃ g, c.legal (c.encode x) g := by
  apply Mural.complete
  obtain ⟨f,b,h⟩ := c.pal.extend (c.val x)
  apply mural_of f b
  intro i
  rw [paint,c.global_value x]
  cases name m y i with
  | none => exact b.symm
  | some n => exact (h n).symm

/-! ### Rows into assignments -/

variable (r : Choices (layout m y))

/-- Named packet occurrence at worker u. -/
def At (o : Option (Name p V)) (u : p.Worker) (v : p.Packet) :=
  ∃ s, name m y (u,s) = o ∧ c.sheets r (u,s) = v

abbrev row (s : Place p) (i) := (r s).val i

include c
lemma total (s i) :
    ∑ l, (row r s i).len l = width m (refAt m y s i) :=
  (r s).property.total i |>.trans (c.fields.layoutW c.ok y s i)

lemma meta_at (s i v k) (e : refAt m y s i = some (.inl v)) :
    c.At r (some (.inl v,.inl k)) s.1 ((row r s i).widths k) := by
  refine ⟨.inr ⟨s.2,.inl (i,k)⟩,?_,?_⟩
  · simp [name,entry,layoutF,e,pin,live]
  · simp [sheets,content,Desc.pack,layoutF,e,pin,row]

lemma block_at (s i j) (l : j < pages p (width m (refAt m y s i))) :
    c.At r ((live y (refAt m y s i)).map fun t ↦ (t,part j)) s.1
      ((row r s i).block j) := by
  have lt : j < (layout m y s).space i := by rw [Desc.space,c.fields.layoutW c.ok]; exact l
  have n := (start_lt _ _ lt).trans_le (c.sound.feasible s)
  refine ⟨.inr ⟨s.2,.inr ⟨_,n⟩⟩,?_,?_⟩
  · simp [name,entry,entryData,locate_start _ _ lt]
  · exact Desc.pack_block (layout m y s) _ i j lt n


lemma jack_at (u j i w) (e : source m y u j = some i) (l : w < p.w) :
    c.At r (some (.inr i,part w)) u ((Strip.ofPin (c.pins i)).block w) := by
  refine ⟨.inl (j,⟨w,l⟩),by simp [name,e],?_⟩
  rw [sheets,content,jacks',reroute_jacks c.ok,e]
  rfl

variable {g} (h : c.legal r g)
include h

lemma at_eq {n : Name p V} {u u' v v'}
    (a : c.At r (some n) u v) (b : c.At r (some n) u' v')
    (e : high n.1 = none ∨ u = u') : v = v' := by
  obtain ⟨i,ai,rfl⟩ := a
  obtain ⟨j,bj,rfl⟩ := b
  rcases e with l|rfl
  · exact (c.sound.reliable c.pal).connect h (k := n)
      (by simp [key,mark,ai,l]) (by simp [key,mark,bj,l])
  · exact (h u).mono (.inl i) (.inl j) (by simp [projectHere,paint,ai,bj])

lemma at_zero {u v} (a : c.At r none u v) : v = blank p := by
  obtain ⟨i,ai,rfl⟩ := a
  exact (h u).zero (.inl i) (by simp [projectHere,paint,ai])


lemma var {s i s' i' v} (e : refAt m y s i = some (.inl v))
    (e' : refAt m y s' i' = some (.inl v)) :
    row r s i = row r s' i' := by
  refine Strip.eq_of_block (c.total r s i) ?_ (fun j l ↦ ?_)
  · exact Strip.eq_len
      (fun l ↦ ((r s).property.small i l).trans_lt c.fields.word)
      (fun l ↦ ((r s').property.small i' l).trans_lt c.fields.word)
      (fun k ↦ c.at_eq r h (c.meta_at r _ _ _ k e) (c.meta_at r _ _ _ k e') (.inl rfl))
  · have a := c.block_at r s i j l
    have b := c.block_at r s' i' j (by rwa [e',← e])
    rw [e] at a
    rw [e'] at b
    exact c.at_eq r h (n := (.inl v,part j)) a b (.inl rfl)

lemma portPin {s i j} (e : refAt m y s i = some (.inr j)) :
    row r s i = Strip.ofPin (c.pins j) := by
  refine Strip.eq_of_block (c.total r s i) ?_ (fun w l ↦ ?_)
  · exact funext fun k ↦ (r s).property.fixed i k (by rw [layoutF,e]; rfl)
  · have a := c.block_at r s i w l
    simp only [e,width,pages_Q] at l
    rw [e,live] at a
    split at a
    next f =>
      obtain ⟨u,j',bj,g⟩ := c.sound.mate e f
      exact c.at_eq r h (n := (.inr j,part w)) a (c.jack_at r u j' j w bj l)
        (g.imp_right Eq.symm)

    next f =>
      have hz : c.pins j = 0 := pin_zero _ _ _ _ (by simpa using f)
      rw [hz,Strip.block_ofPin_zero]
      exact c.at_zero r h a

lemma encoded : r ∈ Set.range c.encode := by
  choose s i e using c.sound.ref_v c.ok
  let x : m.Vars := fun v ↦ ⟨row r (s v) (i v), fun l ↦ by
      simpa [row,Strip.len] using (r (s v)).property.small (i v) (p.lane l),
    by rw [← Strip.total, c.total, e]; rfl⟩
  refine ⟨x,funext fun j ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  symm
  change row r j k = c.strip x (refAt m y j k)
  rcases t : refAt m y j k with _|(v|i)
  · exact strip_empty _ (by rw [c.total,t]; rfl)
  · exact c.var r h t (e v)
  · exact c.portPin r h t

omit h

lemma correct [Fintype V] (lut : LUT p) :
    (∑ r, ∑ g, if c.legal r g then weight lut _ r else 0) = m.eval lut c.pins := by
  unfold Plate.eval
  symm
  apply Fintype.sum_of_injective c.encode c.inj
  · intro r nr
    exact Finset.sum_eq_zero fun g _ ↦ _root_.ite_eq_right (fun t ↦ nr (c.encoded r t))
  · intro x
    obtain ⟨g,t⟩ := c.complete x
    rw [Fintype.sum_eq_single g,_root_.ite_eq_left t,c.weight_eq]
    intro g' ne
    exact _root_.ite_eq_right (fun t' ↦ ne ((c.sound.reliable c.pal).unique t' t))

end Case
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Compiler
