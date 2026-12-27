module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fair

/-!
# Fair weather charges
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

variable {I : Type}

/-- Basic-label, strong in regime H. -/
abbrev Safe (u : I → ℝ) {X Y : I → Fog R} (f : ∀ i, X i ⟶ Y i) :=
  SRWt R.W.tameΛ .H u (fun _ => Label.basic) (fun i => (f i).mat)

/-- Same, integral. -/
abbrev Dry (u : I → ℝ) {X Y : I → Fog R} (f : ∀ i, X i ⟶ Y i) :=
  IRWt R.W.tameΛ .H u (fun _ => Label.basic) (fun i => (f i).mat)

variable {u : I → ℝ} {X : I → Shore R} {p : ∀ i, (X i).QPilot}
variable {a : I → Caps}

namespace Fair
variable {q r : ℝ}
variable (g : Fair u p) (h : q ≤ r) (m : TightPole u a)
include g m

lemma board (t : ℝ) :
    Safe u (fun i => (p i).chart.board h t (a i)) :=
  g.service.sound R.W.extend_rembed.toRTransport g.fleet (Raw.pack _) m h t

lemma stage_inr :
    Safe u (fun i => ((p i).chart.stage h (a i)).inr) :=
  g.service.soundSplit_s R.W.extend_rembed.toRTransport g.fleet (Raw.pack _) m h

end Fair

namespace Fleet
variable (g : Fleet u X) (q : ℝ) (m : TightPole u a)
include g m

lemma port_inl : Dry u (fun i => ((X i).portFrame q (a i)).inl) :=
  R.W.extend_rembed.toRTransport.rwt (g.docked (Raw.pack _) q m).incl.up

lemma port_inr : Dry u (fun i => ((X i).portFrame q (a i)).inr) :=
  R.W.extend_rembed.toRTransport.rwt (g.docked (Raw.pack _) q m).sec.up

lemma port_fst : Dry u (fun i => ((X i).portFrame q (a i)).fst) :=
  R.W.extend_rembed.toRTransport.rwt (g.docked (Raw.pack _) q m).ret

lemma port_snd : Dry u (fun i => ((X i).portFrame q (a i)).snd) :=
  R.W.extend_rembed.toRTransport.rwt (g.docked (Raw.pack _) q m).proj

lemma kick (r : ℝ) : Dry u (fun i => (X i).kickBack q r (a i)) :=
  R.W.extend_rembed.toRTransport.rwt (XTide.Fleet.kick g (Raw.pack _) r q m)

lemma raise {s t : ℝ} (h : s ≤ t) :
    Dry u (fun i => (fog R).map ((X i).raise h (.refl (a i)))) := by
  simp only [raise_eq]
  exact R.W.extend_rembed.toRTransport.rwt (g.liftΓ (Raw.pack _) m h)

end Fleet

namespace Fair
variable {q r : ℝ}
variable (g : Fair u p) (h : q ≤ r) (m : TightPole u a)
include g m

lemma stage_snd :
    Safe u (fun i => ((p i).chart.stage h (a i)).snd) :=
  g.board h m r

lemma stage_fst :
    Safe u (fun i => ((p i).chart.stage h (a i)).fst) :=
  (g.fleet.kick q m r).strong

lemma stage_inl :
    Safe u (fun i => ((p i).chart.stage h (a i)).inl) :=
  (g.fleet.raise m h).strong

end Fair

end BSD.P4.Shore

namespace BSD.P4.Calm.Legal

open _root_.CategoryTheory CategoryTheory Shore

variable {R : P2.Realization} {X Y : Calm R} {p : X.QPilot} {p' : Y.QPilot} {f : X ⟶ Y}

@[reassoc]
theorem sectionMap_board (hf : Legal p p' f) {q r t t' : ℝ} (h : q ≤ r)
    {a b : Caps} (pay : f.carry.Pays t a t' b) :
    (fog R).map pay.sectionMap ≫ p'.chart.board h t' b =
      p.chart.board h t a ≫ (cabin R).map (hf.dmap h) :=
  Chart.natural h (hf.deck h) pay

end BSD.P4.Calm.Legal

end OAI.NumberTheory.BirchSwinnertonDyer
