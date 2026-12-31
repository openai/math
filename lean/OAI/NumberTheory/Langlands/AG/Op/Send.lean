module

public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Using operations in context

Formulas for `Op.send`. To keep track of all pullbacks, hypotheses often quantify
over all generalized elements (arrows).
-/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {X Y Z U V T S N : Space k} {f : Y ⟶ X}

lemma send_apply (α : Op f) [Good T] (a : T ⟶ X) (b : pb f a ⟶ S) (x : CH T) :
    α.send a b x = push b (α.act (pb.isPullback f a) x) := rfl

/-- `send` as a linear map. -/
@[expose] def sendₗ [Good T] (a : T ⟶ X) (b : pb f a ⟶ S) :
    Op f →ₗ[ℚ] CH T →ₗ[ℚ] CH S :=
  (actₗ (pb.isPullback f a)).compr₂ (push b)

lemma sendₗ_apply (α : Op f) [Good T] (a : T ⟶ X) (b : pb f a ⟶ S) :
    sendₗ a b α = α.send a b := rfl

lemma HasDegree.send [Good T] [Good S] {α : Op f} {i : ℤ} (ha : α.HasDegree i)
    (hf : BRep f) {a : T ⟶ X} {b : pb f a ⟶ S} (hb : BProper b)
    {j : ℤ} {x : CH T} (hx : x ∈ grade T j) : α.send a b x ∈ grade S (j-i) := by
  rw [send_apply]

  have := hf (pb.isPullback f a)
  exact BMLaws.push_grade hb (ha _ hx)

lemma send_push [Good T] [Good U] [Good S] (α : Op f) (hf : BRep f)
    {a : T ⟶ X} {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a)
    {a' : U ⟶ X} {b' : pb f a' ⟶ S} (hb : BProper b')
    {c : T ⟶ U} (hc : BProper c) (e : c ≫ a' = a) {b : V ⟶ S}
    (compat : ∀ d : V ⟶ pb f a',
      d ≫ pb.fst _ _ = v → d ≫ pb.snd _ _ = p ≫ c → d ≫ b' = b)
    (x : CH T) :
    α.send a' b' (push c x) = push b (α.act t x) := by
  obtain ⟨d, s, hd⟩ := map_pb t (pb.isPullback f a') e
  have := hf t
  have := hf (pb.isPullback f a')
  rw [send_apply, α.natural t _ hc e hd s.w]
  exact push_push_eq (hc.base s.flip) hb (compat _ hd s.w) _

lemma push_send [Good T] [Good S] [Good N] (α : Op f) (hf : BRep f)
    {a : T ⟶ X} {b : pb f a ⟶ S} (hb : BProper b)
    {c : S ⟶ N} (hc : BProper c) (x : CH T) :
    push c (α.send a b x) = α.send a (b ≫ c) x := by
  have := hf (pb.isPullback f a)
  exact push_push_eq hb hc rfl _

lemma send_naturality [Good T] [Good U] [Good S] [Good N] (α : Op f) (hf : BRep f)
    {a : T ⟶ X} {b : pb f a ⟶ S} (hb : BProper b)
    {a' : U ⟶ X} {b' : pb f a' ⟶ N} (hb' : BProper b')
    {c : T ⟶ U} {r : S ⟶ N} (hc : BProper c) (hr : BProper r) (e : c ≫ a' = a)
    (compat : ∀ d : pb f a ⟶ pb f a',
      d ≫ pb.fst _ _ = pb.fst .. →
      d ≫ pb.snd _ _ = pb.snd .. ≫ c →
      d ≫ b' = b ≫ r)
    (x : CH T) :
    α.send a' b' (push c x) = push r (α.send a b x) := by
  rw [push_send _ hf hb hr]
  exact α.send_push hf (pb.isPullback f a) hb' hc e compat x

lemma send_act [Good T] [Good S] (α : Op f) (hf : BRep f)
    {a : T ⟶ X} {b : pb f a ⟶ S} (hb : BProper b)
    {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a) (x : CH T) :
    α.send a b x = push (pb.lift v p t.w ≫ b) (α.act t x) := by
  have h := α.send_push hf t hb (.id T) (Category.id_comp _)
    (b := pb.lift v p t.w ≫ b)
    (fun d hd hd' => by
      rw [show d = pb.lift v p t.w by exact pb.hom_ext hd hd']) x
  rwa [BMLaws.push_id] at h

lemma send_unit [Good T] [Good S] {a : T ⟶ X} {b : pb (𝟙 X) a ⟶ S} (hb : BProper b)
    (x : CH T) :
    (unit X).send a b x = push (pb.lift a (𝟙 _) (by simp) ≫ b) x := by
  rw [send_act _ (.id X) hb (.id_vert a), unit_act]

lemma send_post_act [Good T] [Good S] (α : Op f) {h : Z ⟶ X} (hh : BRep h)
    {j : Y ⟶ Z} (hj : BProper j) (e : j ≫ h = f)
    {a : T ⟶ X} {b : pb h a ⟶ S} (hb : BProper b)
    {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a) (x : CH T) :
    (α.post j e).send a b x =
      push (pb.lift (v ≫ j) p (by rw [Category.assoc, e, t.w]) ≫ b) (α.act t x) := by
  subst f
  obtain ⟨d, s, hd⟩ := split_pb t (pb.isPullback h a)
  have := hh (pb.isPullback h a)
  have := (hj.rep.comp hh) t
  rw [send_apply, post_act _ hj hh _ s hd t]
  refine push_push_eq (hj.base s) hb ?_ _
  congr 1
  exact pb.hom_ext s.w.symm hd

lemma send_post [Good T] [Good S] (α : Op f) {h : Z ⟶ X} (hh : BRep h)
    {j : Y ⟶ Z} (hj : BProper j) (e : j ≫ h = f)
    {a : T ⟶ X} {b : pb h a ⟶ S} (hb : BProper b) (x : CH T) :
    (α.post j e).send a b x =
      α.send a (pb.lift (pb.fst .. ≫ j) (pb.snd ..) (by
        rw [Category.assoc, e, pb.condition]) ≫ b) x :=
  send_post_act α hh hj e hb (pb.isPullback f a) x

lemma send_base [Good T] [Good S] (α : Op f) {g : V ⟶ U} {c : V ⟶ Y} {r : U ⟶ X}
    (t : IsPullback c g f r) (hf : BRep f)
    {a : T ⟶ U} {b : pb g a ⟶ S} {a' : T ⟶ X} {b' : pb f a' ⟶ S} (hb' : BProper b')
    (e : a ≫ r = a')
    (compat : pb.lift (pb.fst .. ≫ c) (pb.snd ..) (by
      rw [Category.assoc, t.w, ← Category.assoc, pb.condition, Category.assoc, e]) ≫ b' = b)
    (x : CH T) :
    (α.base t).send a b x = α.send a' b' x := by
  subst a' b
  rw [send_apply, base_act, α.send_act hf hb' ((pb.isPullback g a).paste_horiz t)]

lemma send_route [Good T] [Good S] (α : Op f) {g : V ⟶ U} (hf : BRep f) (hg : BRep g)
    {r : U ⟶ X} {j : pb f r ⟶ V} (hj : BProper j) (ej : j ≫ g = pb.snd ..)
    {a : T ⟶ U} {b : pb g a ⟶ S} (hb : BProper b)
    {a' : T ⟶ X} {b' : pb f a' ⟶ S} (hb' : BProper b')
    (e : a ≫ r = a')
    (compat : ∀ {D : Space k} (z : D ⟶ pb f r) (p : D ⟶ T)
        (h : z ≫ pb.snd .. = p ≫ a),
      pb.lift (z ≫ pb.fst ..) p (by
        rw [Category.assoc, pb.condition, ← Category.assoc, h, Category.assoc, e]) ≫ b' =
      pb.lift (z ≫ j) p (by rw [Category.assoc, ej, h]) ≫ b)
    (x : CH T) :
    (route r j ej α).send a b x = α.send a' b' x := by
  change ((α.base (pb.isPullback f r)).post j ej).send a b x = _
  rw [send_post _ hg hj _ hb]
  exact α.send_base _ hf hb' e (compat _ _ (pb.condition ..)) x

lemma send_bind [Good T] [Good N] [Good S] (α : Op f) {g : V ⟶ U} (β : Op g)
    {h : Z ⟶ X} (hf : BRep f) (hg : BRep g) (hh : BRep h)
    {r : Y ⟶ U} {j : pb g r ⟶ Z} (hj : BProper j) (ej : j ≫ h = pb.snd .. ≫ f)
    {a : T ⟶ X} {b : pb h a ⟶ S} (hb : BProper b)
    {c : pb f a ⟶ N} (hc : BProper c)
    {d : N ⟶ U} {s : pb g d ⟶ S} (hs : BProper s)
    (e : c ≫ d = pb.fst .. ≫ r)
    (compat : ∀ {D : Space k} (z : D ⟶ pb g r) (m : D ⟶ pb f a)
        (eq : z ≫ pb.snd .. = m ≫ pb.fst ..),
      pb.lift (z ≫ pb.fst ..) (m ≫ c) (by
        simp only [Category.assoc, pb.condition, e]
        rw [← Category.assoc, eq, Category.assoc]) ≫ s =
      pb.lift (z ≫ j) (m ≫ pb.snd ..) (by
        rw [Category.assoc, ej, ← Category.assoc, eq]
        simp only [Category.assoc, pb.condition]) ≫ b)
    (x : CH T) :
    (bind r j ej α β).send a b x = β.send d s (α.send a c x) := by

  obtain ⟨D, z, m, t⟩ := obtain_pb (pb.snd g r) (pb.fst f a)
  have rt := pb.isPullback g r
  have at' := pb.isPullback f a
  have := hf at'
  rw [bind_apply, send_post_act _ hh hj _ hb (t.paste_vert at'),
    thenOp_act _ _ hf (hg.base rt) at' t, base_act, α.send_apply]
  refine (β.send_push hg (t.paste_horiz rt) hs hc e ?_ _).symm
  intro q q₁ q₂
  rw [← compat z m t.w]
  congr 1
  exact pb.hom_ext q₁ q₂

end OAI.NumberTheory.Langlands.AG.Op
