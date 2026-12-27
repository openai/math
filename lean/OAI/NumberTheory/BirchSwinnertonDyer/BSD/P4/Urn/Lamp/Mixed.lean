module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Blend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Growth and blending: reindexing and wire tests

* Interactions between growths (arbitrary budget changes and enlargement
  of axes/support) and pulls (no enlargement).
* To witness growths and blendings for pure urns it's enough to lift
  sufficiently high port wire isomorphisms.
* Growth and blending may be checked separately on the pieces of a
  finite partition.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lamp
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {R : Realization} [R.World] {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {b : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}

variable {m n : Letter → ℝ} {κ : Type*} [Finite κ]

public lemma same_push
    {P Q C D : Type*} [Category* P] [Category* Q] [Category* C] [Category* D]
    {F : P ⥤ C} {F' : Q ⥤ D} {G : P ⥤ Q} {H : C ⥤ D}
    (sq : G ⋙ F' ≅ F ⋙ H) {X : C} {u v : Rig F X} (h : u.Same v) :
    (u.push sq).Same (v.push sq) :=
  (h.push sq).congr (H.map_id _)

public lemma same_tensor
    {P Q S C D E : Type*}
    [Category* P] [Category* Q] [Category* S] [Category* C] [Category* D] [Category* E]
    [Preadditive P] [Preadditive Q] [Preadditive S] [Preadditive C] [Preadditive D] [Preadditive E]
    {M : BiAdd P Q S} {N : BiAdd C D E}
    {F : P ⥤ C} {G : Q ⥤ D} {H : S ⥤ E}
    (sq : M.Compare N F G H)
    {X : C} {Y : D} {u u' : Rig F X} {v v' : Rig G Y} (h : u.Same u') (k : v.Same v') :
    (u.tensor sq v).Same (u'.tensor sq v') :=
  (h.tensor sq k).congr (N.map_id _ _)

omit [Finite I] [LinearOrder I] in
private lemma unpull_id
    {X Y : Seen R b A} {u : Rig (saw R b A) X} {t : Rig (saw R b A) Y}
    {g : X ≅ Y}
    (h : (u.pull id .rfl).LIso (t.pull id .rfl) ((Seen.pull (b.comp id) id).mapIso g)) :
    u.LIso t g := by
  erw [Rig.pull_id, Rig.pull_id] at h
  exact h

section mixed
variable {c : Budget β} {B : β → AxBlock ℝ J}
variable {r : β → α} {le : (b.comp r).LinLe c} {e : I ↪ J}
    {h : ∀ i, (A (r i)).Sub e (B i)}
    {u : Urn R b A w} {t : Urn R c B (fun i => (w (r i)).reaxis e)}

public lemma pulls_of_grows {v : Urn R c (A ∘ r) (w ∘ r)}
    (hv : v.Pure m)
    (g : ∀ t, Urn.Pure t m → u.Grows r le (Function.Embedding.refl I)
      (fun i => .refl (A (r i))) t) :
    u.Pulls r le v := by
  -- Test growth into the same support, same axes. Since this is the
  -- identity growth on sensors, the transaction meets the criterion
  -- for a pull. First allow arbitrary target words equalling the required
  -- target, so we can rewrite.
  let P (z : β → Wrd I) (eq : z = w ∘ r) (τ : TMap (OTb b I) (OTb c I)) : Prop :=
    ∀ t : Urn R c (A ∘ r) z, t.Pure m →
      ∃ f : Txn (Obj.change (House.pull A r le.le)) τ u.X t.X,
        ∀ (s : Sonde R c (A ∘ r)) (x : Pt u.X),
          s.sense.Mirror ((t.scan.test s).pt (f.pt x)) ((u.scan.test (s.over b A r)).pt x)
            (.cast (by rw [eq]; rfl))
  suffices H : P (w ∘ r) rfl (Twist.reindexMap r le.lin) by
    obtain ⟨f,hf⟩ := H v hv
    exact ⟨f,fun s x => Sense.Mirror.eq (hf s x)⟩
  have aux : ∀ z (hz : z = w ∘ r) τ, P z hz τ → P (w ∘ r) rfl τ := by
    rintro z rfl; exact fun _ k => k
  have eq : growTw R r le (.refl I) = Twist.reindexMap r le.lin := by
    rw [growTw, inflateTw, Twist.inflateMap_refl]
    rfl
  rw [← eq]
  refine aux (fun i => (w (r i)).reaxis id) (funext fun i => WW.reaxis_id _) _ ?_
  intro t ht
  obtain ⟨f,hf⟩ := g t ht
  refine ⟨f,fun s x => ?_⟩
  erw [(hf s).pt x]
  exact s.sense.grow_self (.refl _) _

-- Descent through a further pull; the input budget upstairs can itself be coarse.
variable {γ : Type} (q : γ → β)
variable {d : Budget γ} (l : (b.comp (r ∘ q)).LinLe d) (k : d.LinLe (c.comp q))

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
public lemma pull_growTw (x : OTb b I) :
    growTw (a := d) R id k e
        (Twist.reindexMap (r ∘ q) l.lin x)
      = Twist.reindexMap q (.refl _) (growTw R r le e x) := by
  change _ = Twist.reindex (Twist.inflate _ _ _) _ _
  rw [Twist.reindex_inflate]
  rfl

public lemma pull_land
    {u' : Urn R d (A ∘ r ∘ q) (w ∘ r ∘ q)}
    {t' : Urn R (c.comp q) (B ∘ q) (fun i => (w (r (q i))).reaxis e)}
    (pu : u.Pulls (r ∘ q) l u') (pt : t.Pulls q .rfl t')
    (g : u'.Grows id k e (fun i => h (q i)) t')
    (x : OTb b I) (y : OTb c J) (hy : growTw R r le e x = y) (hx : (u.scan.rig x).Represented) :
    (((u.scan.rig x).push (growSquare r le.le _)).pull q .rfl).LIso
      ((t.scan.rig y).pull q .rfl)
      ((Seen.pull (c.comp q) q).mapIso ((growPort R r le e h w).land x y hy)) := by
  let inc := fun i => (h i).subset
  have hu := Rig.lIso_grow_pull r le.le inc q .rfl l.le k.le hx
  let sq := growSquare (R := R) (B := A ∘ r ∘ q) (C := B ∘ q)
    (b := d)
    id k.le (fun i => inc (q i))
  have hu' := hu.same_trans (same_push sq (pu.lIso x))
  let x' := Twist.reindexMap (r ∘ q) l.lin x
  let y' := Twist.reindexMap q (.refl _) y
  have eq : growTw (a := d) R id k e x' = y' :=
    by unfold y'; rw [← hy]; exact pull_growTw q l k x
  exact (g.lIso eq).replace hu'.same_symm (pt.lIso y).same_symm

public lemma after_pulls
    {d : Budget β} {l : (b.comp r).LinLe d} {k : d.LinLe c}
    {u' : Urn R d (A ∘ r) (w ∘ r)}
    (p : u.Pulls r l u') (g : u'.Grows id k e h t) :
    u.Grows r (l.trans k) e h t := by
  refine Scan.GrowPort.exists_fits _ _ _ _ ?_ ?_
  · obtain ⟨f,_⟩ := g
    exact u.scan.pm.conc_high.mono fun _ hx => by
      have hx' := p.conc hx
      have hc := f.conc hx'
      exact hc
  · filter_upwards [u.scan.pm.conc_high] with x hx
    refine unpull_id ?_
    exact pull_land (r := r) (le := l.trans k) (e := e) (h := h) (t := t) id l k p
      (Scan.Pulls.refl _) g x _ rfl (u.scan.repr hx)

end mixed

/-! ## Marker comparisons need only produce lifts on high rectangular wires

By the port existence theorem we need lifts on high sets. Purity's
frame inertia, with the tab margins of a word, guarantees concentration
on wide twists. These margins are compatible with pullback, growth of axes
and multiplication of words on disjoint axes; in particular if the inputs
to a growth/stack operation are wide, so is the output. Thus we get
concentration of the target of all the needed lifts automatically.
-/

@[expose] public section

abbrev Wide {u : Urn R b A w} (hu : u.Pure m) (x : OTb b I) : Prop :=
  x.WideWith (hu.ctrl.tab m)

noncomputable abbrev high (b : Budget α) (I : Type) [Finite I] : Filter (OTb b I) :=
  (Dial.ord b I).rays.high

lemma wide_high {u : Urn R b A w} (hu : u.Pure m) :
    ∀ᶠ x in high b I, Wide hu x := Broad.wide_high _

lemma conc {u : Urn R b A w} {hu : u.Pure m} {x} (hx : Wide hu x) :
    Concentrated u.X x :=
  hu.frame.toInertia.inZero hx

lemma ref_nonneg (R : Realization) [R.World] (b : Budget α) :
    0 ≤ mass (Ctrl.const b.u R.ref) := fun _ => R.b_pos.le.trans R.width_ref.ge

omit [Finite I] [LinearOrder I] in
private lemma patch
    {X Y : Seen R b A} {u : Rig (saw R b A) X} {t : Rig (saw R b A) Y} {g : X ≅ Y}
    (col : α → κ) (hu : u.Represented) (ht : t.Represented)
    (h : ∀ j, (u.slice col j).LIso (t.slice col j) ((Seen.slice col j).mapIso g)) :
    u.LIso t g :=
  ⟨Rig.lift_patch col hu ht (fun j => (h j).hom), Rig.lift_patch col ht hu (fun j => (h j).inv)⟩

section grow
variable {c : Budget α} {B : α → AxBlock ℝ J}
variable {le : b.LinLe c} {e : I ↪ J} {h : ∀ i, (A i).Sub e (B i)}
    {u : Urn R b A w} {t : Urn R c B (fun i => (w i).reaxis e)}

variable (hu : u.Pure m) (ht : t.Pure m)

variable (le e) in
lemma wide_grow {x} (hx : Wide hu x) : Wide ht (growTw R id le e x) :=
  Broad.wide_inflate (hw := (hu.ctrl.comp id).mono le.lin) e (ref_nonneg R c)
    (hx.reindex id le.lin)

include hu ht

lemma grows_high
    (g : ∀ᶠ x in high b I, Wide hu x →
      ((u.scan.rig x).push (growSquare id le.le _)).LIso
        (t.scan.rig (growTw R id le e x)) ((growPort R id le e h w).land x _ rfl)) :
    u.Grows id le e h t :=
  Scan.GrowPort.exists_fits _ _ _ _
    ((wide_high hu).mono (fun _ hx => conc (wide_grow le e hu ht hx))) ((wide_high hu).mp g)

lemma grows_patch (col : α → κ)
    (g : ∀ j, ∃ u' t', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧
      u'.Grows id (le.comp (fiberIn col j)) e (fun i => h i.val) t') :
    u.Grows id le e h t := by
  refine grows_high hu ht (Eventually.of_forall fun x hx => ?_)
  have hux := u.scan.repr (conc hx)
  refine patch col (hux.push _) (t.scan.repr (conc (wide_grow le e hu ht hx))) fun j => ?_
  obtain ⟨u',t',pu,pt,hg⟩ := g j
  exact pull_land (r := id) (le := le) (e := e) (h := h) (t := t)
    (fiberIn col j) .rfl (le.comp _) pu pt hg x _ rfl hux

lemma grows_wires
    (g : ∀ x, ((u.scan.rig x).push (growSquare id le.le _)).LIso
      (t.scan.rig (growTw R id le e x)) ((growPort R id le e h w).land x _ rfl)) :
    u.Grows id le e h t :=
  grows_high hu ht (Eventually.of_forall fun x _ => g x)

end grow

section blend
variable {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K} {v : α → Wrd J}
variable {e : I ↪ K} {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R b A w} {t : Urn R b B v}
    {z : Urn R b C (fun i => (w i).reaxis e * (v i).reaxis f)}

variable (hu : u.Pure m) (ht : t.Pure m) (hz : z.Pure m)

variable (e f) in
lemma wide_join (dj : Disjoint (Set.range e) (Set.range f)) {x y}
    (hx : Wide hu x) (hy : Wide ht y) :
    Wide hz (joinTw R b e f x y) :=
  Broad.wide_stack e f dj (ref_nonneg R b) hx hy

include hz in
private lemma empty_blends [IsEmpty α] : u.Blends t e f h k hd z := by
  -- all twists wide on this empty plot
  have wd (q : OTb b K) : Wide hz q := by
    have nq : q.Null := by
      intro a b
      have : q.seam.atPair a b = 0 := Ctrl.ext (funext fun i => isEmptyElim i)
      rw [this]; exact zero_mem _
    exact nq.wideWith_iff.mpr (fun _ i => isEmptyElim i)
  refine Scan.StackPort.exists_fits _ _ _ _
    (p := fun _ => True) (q := fun _ => True)
    (Eventually.of_forall fun _ => trivial) (Eventually.of_forall fun _ => trivial)
    (fun _ _ _ _ => conc (wd _)) (fun _ _ _ _ => ⟨⟨0,?_⟩,⟨0,?_⟩⟩) <;>
    exact funext fun s => isEmptyElim s.i

include hu ht hz

lemma blends_high {p : OTb b I → Prop} {q : OTb b J → Prop}
    (hp : ∀ᶠ x in high b I, p x) (hq : ∀ᶠ y in high b J, q y)
    (g : Disjoint (Set.range e) (Set.range f) →
      ∀ x y, p x → q y → Wide hu x → Wide ht y →
        ((u.scan.rig x).tensor (tensorSquare _) (t.scan.rig y)).LIso
          (z.scan.rig (joinTw R b e f x y)) ((stackPort R b e f h k hd w v).land x y _ rfl)) :
    u.Blends t e f h k hd z := by
  cases isEmpty_or_nonempty α with
  | inl _ => exact empty_blends hz
  | inr hi =>
    obtain ⟨i⟩ := hi
    have dj := (h i).disjoint (k i) (hd i)
    exact Scan.StackPort.exists_fits _ _ _ _
      (hp.and (wide_high hu)) (hq.and (wide_high ht))
      (fun _ _ hx hy => conc (wide_join e f hu ht hz dj hx.2 hy.2))
      (fun x y hx hy => g dj x y hx.1 hy.1 hx.2 hy.2)

omit hu ht hz [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [Finite K] [LinearOrder K] in
lemma pull_joinTw
    (q : β → α) (e : I ↪ K) (f : J ↪ K) (x : OTb b I) (y : OTb b J) :
    joinTw R (b.comp q) e f (Twist.reindexMap q (.refl _) x)
      (Twist.reindexMap q (.refl _) y) =
        Twist.reindexMap q (.refl _) (joinTw R b e f x y) := by
  change _ = Twist.reindex (Twist.boxplus _ (x.inflate _ _) (y.inflate _ _)) _ _
  rw [Twist.reindex_boxplus, Twist.reindex_inflate, Twist.reindex_inflate]
  rfl

lemma blends_patch (col : α → κ)
    (g : ∀ j, ∃ u' t' z', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧ z.Pulls (fiberIn col j) .rfl z' ∧
      u'.Blends t' e f (fun i => h i.val) (fun i => k i.val) (fun i => hd i.val) z') :
    u.Blends t e f h k hd z := by
  refine blends_high hu ht hz (wide_high hu) (wide_high ht) fun dj x y _ _ hx hy => ?_
  have hr := u.scan.repr (conc hx)
  have hs := t.scan.repr (conc hy)
  have hs' := z.scan.repr (conc (wide_join e f hu ht hz dj hx hy))
  refine patch col (hr.tensor _ hs) hs' fun j => ?_
  obtain ⟨u',t',z',pu,pt,pz,hg⟩ := g j
  let q := fiberIn col j
  let fk : ∀ i, Forked (A i).s (B i).s (C i).s :=
    fun i => ⟨(h i).subset, (k i).subset, hd i⟩
  have h0 := Rig.lIso_tensor_pull fk q .rfl hr hs
  have h1 := h0.same_trans (same_tensor _ (pu.lIso x) (pt.lIso y))
  exact (hg.lIso (pull_joinTw q e f x y)).replace h1.same_symm (pz.lIso _).same_symm

lemma blends_wires
    (g : ∀ x y, ((u.scan.rig x).tensor (tensorSquare _) (t.scan.rig y)).LIso
      (z.scan.rig (joinTw R b e f x y))
      ((stackPort R b e f h k hd w v).land x y _ rfl)) :
    u.Blends t e f h k hd z :=
  blends_high hu ht hz (wide_high hu) (wide_high ht) (fun _ x y _ _ _ _ => g x y)

end blend

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Lamp
